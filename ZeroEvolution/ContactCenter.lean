/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleMeans
import ZeroEvolution.LogKernel

noncomputable section
open Filter MeasureTheory Metric Real Set
open scoped Topology
namespace ZeroEvolution

private theorem meanKernel_truncated {r : ℝ} (hr : 0 < r) (w a : ℂ) :
    meanKernel w r a = truncatedLogKernel r w a := by
  simp [meanKernel, truncatedLogKernel, Real.log_div (lt_max_of_lt_left hr).ne'
    (lt_max_of_lt_left zero_lt_one).ne']

/-- The logarithmic slope of the normalized Jensen circle means at an arbitrary
center equals its atomic mass, without assumptions on the rest of the measure. -/
theorem circle_mean_atom (μ : FiniteMeasure ℂ) (w : ℂ) :
    Tendsto (fun r : ℝ => (∫ a, meanKernel w r a ∂μ) / log r)
      (𝓝[>] 0) (𝓝 ((μ : Measure ℂ).real {w})) := by
  let B := Real.log (1+‖w‖) + 1
  have hB : 0 ≤ Real.log (1+‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, log r < -1 :=
    tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a : ℂ, ‖meanKernel w r a / log r‖ ≤ B := by
    filter_upwards [hrpos, hsmall, (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
      nhdsWithin_le_nhds] with r hr hs h₁ a
    have h := norm_truncatedLogKernel hr h₁.le (le_refl ‖w‖) a
    rw [Real.log_div (by positivity) hr.ne'] at h
    rw [norm_div, meanKernel_truncated hr, Real.norm_eq_abs (log r), abs_of_neg (by linarith)]
    apply (div_le_iff₀ (by linarith)).mpr
    unfold B
    nlinarith [mul_nonneg hB (show 0 ≤ -log r-1 by linarith)]
  let f := ({w} : Set ℂ).indicator (fun _ => (1:ℝ))
  have hp (a : ℂ) : Tendsto (fun r => meanKernel w r a / log r) (𝓝[>] 0) (𝓝 (f a)) := by
    by_cases h : a = w
    · subst a
      simp only [f, indicator_of_mem (mem_singleton w)]
      have hl := (tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_log_nhdsGT_zero.const_div_atBot (Real.log (max 1 ‖w‖)))
      rw [sub_zero] at hl
      apply hl.congr'
      filter_upwards [hrpos, hsmall] with r hr hs
      rw [meanKernel_truncated hr, truncatedLogKernel, sub_self, norm_zero, max_eq_left hr.le,
        sub_div, div_self (by linarith)]
    · have hd : 0 < ‖w-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
      simp only [f, indicator_of_notMem (show a ∉ ({w}:Set ℂ) from h)]
      apply (tendsto_log_nhdsGT_zero.const_div_atBot (log ‖w-a‖ - log (max 1 ‖a‖))).congr'
      filter_upwards [hrpos, (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with r hr hrd
      simp [meanKernel_truncated hr, truncatedLogKernel, max_eq_right hrd.le]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure ℂ))
    (F := fun r a => meanKernel w r a / log r) (f := f) (fun _ => B)
    (hrpos.mono fun r hr => ((continuous_meanKernel w hr).div_const _).aestronglyMeasurable)
    (hbound.mono fun r h => ae_of_all _ h) (integrable_const _) (ae_of_all _ hp)
  simpa only [integral_div, f, integral_indicator_const _ (measurableSet_singleton w),
    smul_eq_mul, mul_one] using h

/-- At a nonatom the circle mean grows sublogarithmically as the radius shrinks. -/
theorem circle_mean_nonatom {μ : FiniteMeasure ℂ} {w : ℂ} (hw : (μ : Measure ℂ) {w} = 0) :
    Tendsto (fun r : ℝ => (∫ a, meanKernel w r a ∂μ) / log r) (𝓝[>] 0) (𝓝 0) := by
  simpa [measureReal_def, hw] using circle_mean_atom μ w

end ZeroEvolution
