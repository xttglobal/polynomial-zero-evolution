/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactOrder
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

noncomputable section
open Filter MeasureTheory Metric Real Set
open scoped Topology ENNReal
namespace ZeroEvolution

private def meanIncrement (w : ℂ) (r ε : ℝ) (a : ℂ) :=
  (meanKernel w (r*exp ε) a - meanKernel w r a) / ε

private theorem meanIncrement_eq (w a : ℂ) {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    meanIncrement w r ε a =
    (log (max (r*exp ε) ‖w-a‖) - log (max r ‖w-a‖))/ε := by
  unfold meanIncrement meanKernel
  rw [log_div (lt_max_of_lt_left (mul_pos hr (exp_pos _))).ne' (lt_max_of_lt_left zero_lt_one).ne',
    log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne']
  ring

private theorem meanIncrement_bounds (w a : ℂ) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    0 ≤ meanIncrement w r ε a ∧ meanIncrement w r ε a ≤ 1 := by
  rw [meanIncrement_eq w a hr]
  have hx : 1 ≤ exp ε := Real.one_le_exp he.le
  have hm : r ≤ r*exp ε := le_mul_of_one_le_right hr.le hx
  have hp : 0 < max r ‖w-a‖ := lt_max_of_lt_left hr
  have hu : max (r*exp ε) ‖w-a‖ ≤ max r ‖w-a‖ * exp ε := by
    apply max_le
    · gcongr; apply le_max_left
    · exact (le_max_right ..).trans (le_mul_of_one_le_right hp.le hx)
  have hlog := Real.log_le_log (lt_max_of_lt_left (mul_pos hr (exp_pos _))) hu
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at hlog
  exact ⟨div_nonneg (sub_nonneg.mpr (log_le_log hp (max_le_max_right _ hm))) he.le,
    (div_le_one he).mpr (by linarith)⟩

/-- The right logarithmic derivative of the Jensen mean recovers the charge of
the closed disk, including any charge on its circumference. -/
theorem closedBall_mass_from_means (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε => ((∫ a, meanKernel w (r*exp ε) a ∂μ) - ∫ a, meanKernel w r a ∂μ) / ε)
      (𝓝[>] 0) (𝓝 ((μ : Measure ℂ).real (closedBall w r))) := by
  let D := closedBall w r
  let f := D.indicator (fun _ => (1:ℝ))
  have hepos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hp (a : ℂ) : Tendsto (fun ε => meanIncrement w r ε a) (𝓝[>] 0) (𝓝 (f a)) := by
    by_cases ha : a ∈ D
    · have hd : ‖w-a‖ ≤ r := by simpa [D, mem_closedBall, dist_eq_norm'] using ha
      apply tendsto_const_nhds.congr'
      filter_upwards [hepos] with ε he
      have hm := le_mul_of_one_le_right hr.le (Real.one_le_exp he.le)
      simp [f, ha, meanIncrement_eq w a hr, max_eq_left hd, max_eq_left (hd.trans hm),
        log_mul hr.ne' (exp_pos _).ne', he.ne']
    · have hd : r < ‖w-a‖ := by simpa [D, mem_closedBall, dist_eq_norm'] using ha
      have hl : Tendsto (fun ε : ℝ => r*exp ε) (𝓝[>] 0) (𝓝 r) := by
        simpa using ((Real.continuous_exp.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul r
      apply tendsto_const_nhds.congr'
      filter_upwards [hl.eventually_lt_const hd] with ε he
      simp [f, ha, meanIncrement_eq w a hr, max_eq_right hd.le, max_eq_right he.le]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure ℂ))
    (F := fun ε a => meanIncrement w r ε a) (f := f) (fun _ => (1:ℝ))
    (.of_forall fun ε => (((continuous_meanKernel w (mul_pos hr (exp_pos ε))).sub
      (continuous_meanKernel w hr)).div_const _).aestronglyMeasurable)
    (hepos.mono fun ε he => ae_of_all _ fun a => by
      have h := meanIncrement_bounds w a hr he
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
    (integrable_const _) (ae_of_all _ hp)
  simpa only [meanIncrement, integral_div, integral_sub (integrable_meanKernel μ w (mul_pos hr (exp_pos _)))
    (integrable_meanKernel μ w hr), f, D, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one] using hlim

/-- The a.e. logarithmic potential determines its entire finite planar measure,
even when it is known only up to an additive constant. -/
theorem measure_eq_of_normalizedPotential_ae {μ ν : FiniteMeasure ℂ} {c : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), normalizedPotential μ z = normalizedPotential ν z + c) :
    μ = ν := by
  have he (w : ℂ) {r : ℝ} (hr : 0 < r) :
      (∫ a, meanKernel w r a ∂μ) = (∫ a, meanKernel w r a ∂ν) + c := by
    apply le_antisymm (mean_comparison_of_ae (h.mono fun _ e => e.le) w hr)
    have h' := mean_comparison_of_ae (μ := ν) (ν := μ) (c := -c) (h.mono fun z e => by linarith) w hr
    linarith
  have hball (w : ℂ) {r : ℝ} (hr : 0 < r) : (μ : Measure ℂ) (closedBall w r) =
      (ν : Measure ℂ) (closedBall w r) := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    apply tendsto_nhds_unique (closedBall_mass_from_means μ w hr)
    apply (closedBall_mass_from_means ν w hr).congr
    intro ε
    rw [he w (mul_pos hr (exp_pos _)), he w hr]; ring
  let m := (μ : Measure ℂ) + (ν : Measure ℂ)
  have hd : (μ : Measure ℂ).rnDeriv m =ᵐ[m] (ν : Measure ℂ).rnDeriv m := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv (μ : Measure ℂ) m,
      Besicovitch.ae_tendsto_rnDeriv (ν : Measure ℂ) m] with w hm hn
    apply tendsto_nhds_unique hm (hn.congr' ?_)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with r hr
    rw [hball w hr]
  apply FiniteMeasure.toMeasure_injective
  calc
    _ = m.withDensity ((μ : Measure ℂ).rnDeriv m) :=
      (Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right _)).symm
    _ = m.withDensity ((ν : Measure ℂ).rnDeriv m) := withDensity_congr_ae hd
    _ = _ := Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right' _)

end ZeroEvolution
