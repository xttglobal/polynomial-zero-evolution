/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactJensen

noncomputable section
open MeasureTheory Metric Filter Real Set
open scoped Topology
namespace ZeroEvolution

theorem measurable_normalizedPotential (μ : FiniteMeasure ℂ) :
    Measurable (normalizedPotential μ) := by
  let G (p : ℂ × ℂ) := Real.log ‖p.1-p.2‖ - Real.log (max 1 ‖p.2‖)
  have h : Measurable G := by dsimp [G]; fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem meanKernel_local_bound (w a : ℂ) (r : ℝ) (hr : 0 < r) (R : ℝ) (hw : ‖w‖ ≤ R) :
    ‖meanKernel w r a‖ ≤ Real.log (r/min 1 r) + Real.log ((1+R)/(min 1 r)) := by
  let d := min 1 r
  have hd : 0 < d := lt_min zero_lt_one hr
  have hdr : d ≤ r := min_le_right .. 
  have hδ := norm_truncatedLogKernel hd (min_le_left ..) hw a
  have hp : 0 < max d ‖w-a‖ := lt_max_of_lt_left hd
  have hq : 0 < max r ‖w-a‖ := lt_max_of_lt_left hr
  have hD : 0 < max 1 ‖a‖ := lt_max_of_lt_left zero_lt_one
  have hratio : max r ‖w-a‖ / max d ‖w-a‖ ≤ r/d := by
    apply (div_le_iff₀ hp).mpr
    apply max_le
    · calc r = (r/d)*d := (div_mul_cancel₀ _ hd.ne').symm
           _ ≤ _ := by gcongr; apply le_max_left
    · exact (le_max_right ..).trans (le_mul_of_one_le_left hp.le ((one_le_div hd).mpr hdr))
  have hg := log_le_log (div_pos hq hp) hratio
  rw [log_div hq.ne' hp.ne'] at hg
  have hh := Real.log_le_log hp (max_le_max_right ‖w-a‖ hdr)
  rw [meanKernel, Real.log_div hq.ne' hD.ne', Real.norm_eq_abs, abs_le]
  rw [truncatedLogKernel, Real.norm_eq_abs, abs_le] at hδ
  change - (log (r/d) + _) ≤ _ ∧ _ ≤ _
  constructor <;> linarith [Real.log_nonneg ((one_le_div hd).mpr hdr)]

theorem integrable_meanKernel (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (meanKernel w r) (μ : Measure ℂ) :=
  (integrable_const _).mono' (continuous_meanKernel w hr).aestronglyMeasurable
    (ae_of_all _ fun a => meanKernel_local_bound w a r hr _ le_rfl)

theorem continuous_mean_potential (μ : FiniteMeasure ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (fun w => ∫ a, meanKernel w r a ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro w
  apply continuousAt_of_dominated (bound := fun _ => log (r/min 1 r) + log ((1+(‖w‖+1))/min 1 r))
  · exact .of_forall fun z => (continuous_meanKernel z hr).aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually_lt_const (show ‖w‖ < ‖w‖+1 by linarith)]
      with z hz
    exact ae_of_all _ (fun a => meanKernel_local_bound z a r hr _ hz.le)
  · exact integrable_const _
  · apply ae_of_all
    intro a
    change ContinuousAt (fun z : ℂ => Real.log ((max r ‖z-a‖)/max 1 ‖a‖)) w
    exact (((continuous_const.max (continuous_id.sub continuous_const).norm).div_const _).log
      (fun z => (div_pos (lt_max_of_lt_left hr) (lt_max_of_lt_left zero_lt_one)).ne')).continuousAt

/-- A planar null set is angular-null on circles of any fixed radius for
almost every center. The angular variable is restricted to a single turn. -/
theorem ae_circles_of_ae {p : ℂ → Prop} (hm : MeasurableSet {z | p z})
    (hp : ∀ᵐ z ∂(volume : Measure ℂ), p z) (r : ℝ) :
    ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ t ∂(volume.restrict (Ioc 0 (2*π))), p (circleMap z r t) := by
  have hf : Measurable (fun q : ℝ × ℂ => circleMap q.2 r q.1) := by unfold circleMap; fun_prop
  apply (Measure.ae_ae_comm (p := fun t z => p (circleMap z r t)) (hf hm)).mp
  apply ae_of_all
  intro t
  simpa [circleMap] using (measurePreserving_add_right (volume : Measure ℂ)
    (circleMap 0 r t)).quasiMeasurePreserving.ae hp

/-- A planar a.e. comparison of two normalized potentials with an additive
constant holds for their means on every circle. -/
theorem mean_comparison_of_ae {μ ν : FiniteMeasure ℂ} {c : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), normalizedPotential μ z ≤ normalizedPotential ν z + c)
    (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ a, meanKernel w r a ∂μ) ≤ (∫ a, meanKernel w r a ∂ν) + c := by
  let ang := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  have he := ae_circles_of_ae (measurableSet_le (measurable_normalizedPotential μ)
    ((measurable_normalizedPotential ν).add_const c)) h r
  have hi (η : FiniteMeasure ℂ) (z : ℂ) :
      Integrable (fun t => normalizedPotential η (circleMap z r t)) ang :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
      (circleAverage_normalizedPotential η z hr).1
  have hh : ∀ᵐ z ∂(volume : Measure ℂ),
      (∫ a, meanKernel z r a ∂μ) ≤ (∫ a, meanKernel z r a ∂ν) + c := by
    filter_upwards [he] with z hz
    rw [← (circleAverage_normalizedPotential μ z hr).2, ← (circleAverage_normalizedPotential ν z hr).2]
    have h₁ := integral_mono_ae (hi μ z) ((hi ν z).add (integrable_const c)) hz
    simp only [Pi.add_apply] at h₁
    rw [integral_add (hi ν z) (integrable_const c), integral_const, smul_eq_mul] at h₁
    have h₂ : ang.real univ = 2*π := by
      rw [show ang = volume.restrict (Ioc 0 (2*π)) from rfl, measureReal_restrict_apply_univ,
        Real.volume_real_Ioc_of_le two_pi_pos.le, sub_zero]
    rw [h₂] at h₁
    simp only [circleAverage, smul_eq_mul, intervalIntegral.integral_of_le two_pi_pos.le]
    change _ ≤ (2*π)⁻¹ * (∫ t, normalizedPotential ν (circleMap z r t) ∂ang) + c
    calc _ ≤ (2*π)⁻¹ * ((∫ t, normalizedPotential ν (circleMap z r t) ∂ang) + 2*π*c) :=
            mul_le_mul_of_nonneg_left h₁ (by positivity)
         _ = _ := by field_simp
  have hw := Measure.dense_of_ae (μ := volume) hh w
  rw [(isClosed_le (continuous_mean_potential μ hr) ((continuous_mean_potential ν hr).add_const c)).closure_eq] at hw
  exact hw

/-- Domination of logarithmic potentials reverses the inequality of individual atoms. -/
theorem atom_comparison_of_ae {μ ν : FiniteMeasure ℂ} {c : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), normalizedPotential μ z ≤ normalizedPotential ν z + c)
    (w : ℂ) : (ν : Measure ℂ).real {w} ≤ (μ : Measure ℂ).real {w} := by
  have hc := (circle_mean_atom ν w).add (tendsto_log_nhdsGT_zero.const_div_atBot c)
  rw [add_zero] at hc
  apply le_of_tendsto_of_tendsto hc (circle_mean_atom μ w)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
    tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)] with r hr hlog
  change _/_ + _/_ ≤ _
  rw [← add_div]
  exact div_le_div_of_nonpos_of_le hlog.le (mean_comparison_of_ae h w hr)

/-- At infinity the same domination orders the total masses in the opposite direction. -/
theorem mass_comparison_of_ae {μ ν : FiniteMeasure ℂ} {c : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), normalizedPotential μ z ≤ normalizedPotential ν z + c) :
    μ.mass ≤ ν.mass := by
  have hc := (circle_mean_mass ν).add (tendsto_log_atTop.const_div_atTop c)
  rw [add_zero] at hc
  suffices (μ.mass : ℝ) ≤ (ν.mass : ℝ) by exact_mod_cast this
  apply le_of_tendsto_of_tendsto (circle_mean_mass μ) hc
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  change _ ≤ _/_ + _/_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (mean_comparison_of_ae h 0 (zero_lt_one.trans hr))
    (Real.log_pos hr).le

end ZeroEvolution
