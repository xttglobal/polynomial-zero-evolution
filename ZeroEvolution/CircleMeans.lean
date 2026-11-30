/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Measures
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Filter MeasureTheory Real Metric
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

/-- Jensen's kernel for a circle of radius r centered at w, with the normalization
at infinity of §2. It is bounded as a function of the pole even without a log moment. -/
def meanKernel (w : ℂ) (r : ℝ) (a : ℂ) :=
  Real.log (max r ‖w-a‖ / max 1 ‖a‖)

theorem continuous_meanKernel (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (meanKernel w r) := by
  unfold meanKernel
  apply Continuous.log
  · exact (continuous_const.max (continuous_const.sub continuous_id).norm).div
      (continuous_const.max continuous_norm) (fun a => (lt_max_of_lt_left zero_lt_one).ne')
  · intro a
    exact (div_pos (lt_max_of_lt_left hr) (lt_max_of_lt_left zero_lt_one)).ne'

private theorem meanKernel_bounds (w a : ℂ) {r : ℝ} (hr : 0 < r) :
    -(log (1+(1+‖w‖)/r)) ≤ meanKernel w r a ∧ meanKernel w r a ≤ log (r+‖w‖+1) := by
  let A := max r ‖w-a‖
  let B := max 1 ‖a‖
  have hrA : r ≤ A := le_max_left ..
  have haA : ‖w-a‖ ≤ A := le_max_right ..
  have hB : 1 ≤ B := le_max_left ..
  have haB : ‖a‖ ≤ B := le_max_right ..
  have hA0 := hr.trans_le hrA
  have hB0 := zero_lt_one.trans_le hB
  have hu : A/B ≤ r+‖w‖+1 := by
    apply (div_le_iff₀ hB0).2
    apply max_le
    · exact (by linarith [norm_nonneg w] : r ≤ r+‖w‖+1).trans
        (le_mul_of_one_le_right (by positivity) hB)
    · nlinarith [norm_sub_le w a, mul_le_mul_of_nonneg_left hB (show 0 ≤ r+‖w‖ by positivity)]
  have hl : B/A ≤ 1+(1+‖w‖)/r := by
    apply (div_le_iff₀ hA0).2
    have h : 1+‖w‖ ≤ (1+‖w‖)/r*A := by
      calc
        _ = (1+‖w‖)/r*r := (div_mul_cancel₀ _ hr.ne').symm
        _ ≤ _ := by gcongr
    apply max_le
    · nlinarith [norm_nonneg w]
    · nlinarith [norm_sub_norm_le a w, norm_sub_rev a w]
  change -log _ ≤ log (A/B) ∧ log (A/B) ≤ _
  have hh := log_le_log (div_pos hB0 hA0) hl
  rw [log_div hB0.ne' hA0.ne'] at hh
  refine ⟨?_, log_le_log (div_pos hA0 hB0) hu⟩
  rw [log_div hA0.ne' hB0.ne']
  linarith

/-- Convergence of the normalized circular means for every finite weak limit. -/
theorem weak_circle_means {ν : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    (hν : Tendsto ν atTop (𝓝 μ)) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => ∫ a, meanKernel w r a ∂(ν n)) atTop
      (𝓝 (∫ a, meanKernel w r a ∂μ)) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (meanKernel w r)
    (continuous_meanKernel w hr) (max (log (1+(1+‖w‖)/r)) (log (r+‖w‖+1))) (fun a => by
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨h₁,h₂⟩ := meanKernel_bounds w a hr
      exact ⟨(neg_le_neg (le_max_left ..)).trans h₁, h₂.trans (le_max_right ..)⟩)
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν f

private theorem relative_mean_bounds {r : ℝ} (hr : 1 < r) (a : ℂ) :
    ‖meanKernel 0 r a / log r‖ ≤ 1 := by
  have hB : 0 < max 1 ‖a‖ := lt_max_of_lt_left zero_lt_one
  have hl : 1 ≤ max r ‖a‖ / max 1 ‖a‖ :=
    (one_le_div hB).mpr (max_le_max hr.le le_rfl)
  have hu : max r ‖a‖ / max 1 ‖a‖ ≤ r := by
    apply (div_le_iff₀ hB).mpr
    apply max_le
    · exact le_mul_of_one_le_right (by linarith) (le_max_left ..)
    · exact (le_max_right ..).trans (le_mul_of_one_le_left hB.le hr.le)
  simp only [meanKernel, zero_sub, norm_neg, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg (log_nonneg hl) (log_pos hr).le)]
  exact (div_le_one (log_pos hr)).mpr (log_le_log (zero_lt_one.trans_le hl) hu)

/-- Logarithmic slope at infinity recovers all the planar mass for any finite measure. -/
theorem circle_mean_mass (μ : FiniteMeasure ℂ) :
    Tendsto (fun r : ℝ => (∫ a, meanKernel 0 r a ∂μ) / log r) atTop (𝓝 (μ.mass : ℝ)) := by
  have hpt (a : ℂ) : Tendsto (fun r => meanKernel 0 r a / log r) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := log (max 1 ‖a‖))).div_atTop tendsto_log_atTop)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop ‖a‖] with r hr ha
    simp only [meanKernel, zero_sub, norm_neg, max_eq_left ha]
    rw [log_div (by positivity) (lt_max_of_lt_left zero_lt_one).ne', sub_div, div_self (log_pos hr).ne']
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure ℂ))
    (F := fun r a => meanKernel 0 r a / log r) (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
        exact ((continuous_meanKernel 0 hr).div_const _).aestronglyMeasurable)
    (by filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
        exact .of_forall (relative_mean_bounds hr))
    (integrable_const _) (.of_forall hpt)
  simp only [integral_div, integral_const, smul_eq_mul, mul_one,
    FiniteMeasure.measureReal_eq_coe_coeFn] at h
  exact h

end ZeroEvolution
