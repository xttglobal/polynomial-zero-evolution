/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace ZeroEvolution

/-- Truncating the numerator leaves the normalization for distant roots intact. -/
def truncatedLogKernel (δ : ℝ) (z b : ℂ) : ℝ :=
  Real.log (max δ ‖z-b‖) - Real.log (max 1 ‖b‖)

theorem continuous_truncatedLogKernel {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun p : ℂ × ℂ => truncatedLogKernel δ p.1 p.2) := by
  unfold truncatedLogKernel
  apply Continuous.sub
  · exact (continuous_const.max (continuous_fst.sub continuous_snd).norm).log
      (fun _ => (lt_of_lt_of_le hδ (le_max_left _ _)).ne')
  · exact (continuous_const.max continuous_snd.norm).log
      (fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')

/-- A single bound on a target disk is valid for every possible root in the plane. -/
theorem norm_truncatedLogKernel {δ R : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ R) (b : ℂ) :
    ‖truncatedLogKernel δ z b‖ ≤ Real.log ((1 + R) / δ) := by
  let A := max δ ‖z-b‖
  let D := max 1 ‖b‖
  have hA : δ ≤ A := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have ha := hδ.trans_le hA
  have hd := zero_lt_one.trans_le hD
  have hR := (norm_nonneg z).trans hz
  have hc : 0 < (1+R)/δ := by positivity
  have hupper : A ≤ D * ((1+R)/δ) := by
    have h₁ : A ≤ D * (1+R) := by
      apply max_le
      · nlinarith [mul_nonneg (sub_nonneg.mpr hD) hR]
      · have := norm_sub_le z b
        have hb : ‖b‖ ≤ D := le_max_right _ _
        nlinarith [mul_nonneg (sub_nonneg.mpr hD) hR]
    have : 1+R ≤ (1+R)/δ := by
      apply (le_div_iff₀ hδ).2
      nlinarith [mul_nonneg hR (sub_nonneg.mpr hδ₁)]
    exact h₁.trans (mul_le_mul_of_nonneg_left this hd.le)
  have hlower : D ≤ A * ((1+R)/δ) := by
    rw [← mul_div_assoc, le_div_iff₀ hδ]
    have hb : ‖b‖ ≤ ‖z-b‖ + ‖z‖ := by
      simpa [dist_eq_norm, norm_sub_rev b z] using dist_triangle b z (0 : ℂ)
    by_cases h : ‖b‖ ≤ 1
    · rw [show D = 1 from max_eq_left h]
      nlinarith [mul_nonneg ha.le hR]
    · rw [show D = ‖b‖ from max_eq_right (le_of_not_ge h)]
      have hn : ‖z-b‖ ≤ A := le_max_right _ _
      calc ‖b‖ * δ ≤ (A + R) * δ :=
              mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = A * δ + R * δ := add_mul _ _ _
        _ ≤ A * 1 + R * A := add_le_add
              (mul_le_mul_of_nonneg_left hδ₁ ha.le) (mul_le_mul_of_nonneg_left hA hR)
        _ = A * (1+R) := by ring
  change |Real.log A - Real.log D| ≤ _
  apply abs_le.mpr
  constructor
  · have h := Real.log_le_log hd hlower
    rw [Real.log_mul ha.ne' hc.ne'] at h
    linarith
  · have h := Real.log_le_log ha hupper
    rw [Real.log_mul hd.ne' hc.ne'] at h
    linarith

theorem truncated_potential_weak_limit {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {μs : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    (hμ : Tendsto μs atTop (𝓝 μ)) (z : ℂ) :
    Tendsto (fun n => ∫ b, truncatedLogKernel δ z b ∂(μs n : Measure ℂ))
      atTop (𝓝 (∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ))) := by
  let f : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _
    ((continuous_truncatedLogKernel hδ).comp (continuous_const.prodMk continuous_id))
    (Real.log ((1+‖z‖)/δ)) (norm_truncatedLogKernel hδ hδ₁ le_rfl)
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f

theorem truncated_potential_integrableOn {δ R : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (ν : FiniteMeasure ℂ) : IntegrableOn
      (fun z => ∫ b, truncatedLogKernel δ z b ∂(ν : Measure ℂ)) (Metric.closedBall (0 : ℂ) R) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  apply (integrable_const (Real.log ((1+R)/δ) * (ν.mass : ℝ))).mono'
    ((continuous_truncatedLogKernel hδ).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall] with z hz
  apply norm_integral_le_of_norm_le_const
  apply ae_of_all
  exact norm_truncatedLogKernel hδ hδ₁ (by simpa [Metric.mem_closedBall] using hz)

/-- Weak convergence gives local L¹ convergence for every positive fixed truncation. -/
theorem truncated_potential_local_L1 {δ R : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hR : 0 ≤ R) {μs : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      ‖(∫ b, truncatedLogKernel δ z b ∂(μs n : Measure ℂ)) -
        ∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ)‖) atTop (𝓝 0) := by
  let P (ν : FiniteMeasure ℂ) (z : ℂ) := ∫ b, truncatedLogKernel δ z b ∂(ν : Measure ℂ)
  let C := Real.log ((1+R)/δ)
  have hC : 0 ≤ C := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hmeas (ν : FiniteMeasure ℂ) : StronglyMeasurable (P ν) :=
    (continuous_truncatedLogKernel hδ).stronglyMeasurable.integral_prod_right'
  have hbound (ν : FiniteMeasure ℂ) {z : ℂ} (hz : ‖z‖ ≤ R) :
      ‖P ν z‖ ≤ C * (ν.mass : ℝ) :=
    norm_integral_le_of_norm_le_const (ae_of_all _ (norm_truncatedLogKernel hδ hδ₁ hz))
  have hm : ∀ᶠ n in atTop, (μs n).mass ≤ μ.mass + 1 :=
    hμ.mass.eventually_le_const (by simp)
  let σ := volume.restrict (Metric.closedBall (0 : ℂ) R)
  haveI : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall _ _).measure_lt_top.ne
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := σ)
    (F := fun n z => ‖P (μs n) z - P μ z‖) (f := fun _ => (0:ℝ))
    (fun _ => C * ((μ.mass : ℝ) + 1) + C * (μ.mass : ℝ))
    (Eventually.of_forall (fun n => ((hmeas _).sub (hmeas _)).norm.aestronglyMeasurable))
    (by
      filter_upwards [hm] with n hn
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall] with z hz
      have hz' : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hmass : ((μs n).mass : ℝ) ≤ (μ.mass : ℝ) + 1 := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans
        (add_le_add ((hbound _ hz').trans (mul_le_mul_of_nonneg_left hmass hC)) (hbound _ hz')))
    (integrable_const _)
    (ae_of_all _ fun z => by
      simpa [P] using ((truncated_potential_weak_limit hδ hδ₁ hμ z).sub_const
        (P μ z)).norm)
  simpa [P, σ] using lim

end ZeroEvolution
