/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactCenter
import ZeroEvolution.NormalizedPotential

noncomputable section
open Filter MeasureTheory Metric Real Set
open scoped Topology
namespace ZeroEvolution

private def rawKernel (z a : ℂ) := Real.log ‖z-a‖ - Real.log (max 1 ‖a‖)

private theorem rawKernel_upper (z a : ℂ) : rawKernel z a ≤ Real.log (1+‖z‖) := by
  have hd : 0 < max 1 ‖a‖ := lt_max_of_lt_left zero_lt_one
  have hz : 0 < 1+‖z‖ := by positivity
  by_cases he : z = a
  · simp only [he, rawKernel, sub_self, norm_zero, Real.log_zero, zero_sub]
    linarith [Real.log_nonneg (le_max_left 1 ‖a‖), Real.log_nonneg (show 1 ≤ 1+‖a‖ by simp)]
  · have hlt : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hu : ‖z-a‖ ≤ (1+‖z‖)*max 1 ‖a‖ := by
      nlinarith [norm_sub_le z a, le_max_right 1 ‖a‖,
        mul_nonneg (norm_nonneg z) (sub_nonneg.mpr (le_max_left 1 ‖a‖))]
    have := Real.log_le_log hlt hu
    rw [log_mul hz.ne' hd.ne'] at this
    unfold rawKernel
    linarith

private theorem rawKernel_circleIntegrable (w a : ℂ) (r : ℝ) :
    CircleIntegrable (rawKernel · a) w r :=
  (circleIntegrable_log_norm_sub_const r).sub (circleIntegrable_const _ _ _)

private theorem single_pole_mean (w a : ℂ) {r : ℝ} (hr : 0 < r) :
    circleAverage (rawKernel · a) w r = meanKernel w r a := by
  unfold rawKernel
  rw [circleAverage_fun_sub (circleIntegrable_log_norm_sub_const r)
    (circleIntegrable_const _ _ _), circleAverage_const,
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne', meanKernel,
    Real.log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne',
    Real.posLog_eq_log_max_one (by positivity), ← Real.log_mul hr.ne' (by positivity),
    mul_max_of_nonneg _ _ hr.le]
  simp [hr.ne', ← mul_assoc]

/-- The absolute angular log integral is integrable over all source points,
including arbitrarily distant poles. -/
theorem circle_logKernel_integrable (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℝ × ℂ => Real.log ‖circleMap w r p.1 - p.2‖ - Real.log (max 1 ‖p.2‖))
      ((volume.restrict (Ioc 0 (2*π))).prod (μ : Measure ℂ)) := by
  let T := 2*Real.pi
  have hT : 0 < T := Real.two_pi_pos
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let F (θ : ℝ) (a : ℂ) := rawKernel (circleMap w r θ) a
  let C := Real.log (1+‖w‖+r)
  let B := Real.log ((1+‖w‖)/(min 1 r))
  have hmi : 0 < min 1 r := lt_min zero_lt_one hr
  have hC : 0 ≤ C := Real.log_nonneg (by linarith [norm_nonneg w])
  have hup (θ : ℝ) (a : ℂ) : F θ a ≤ C := by
    apply (rawKernel_upper _ _).trans
    apply Real.log_le_log (by positivity)
    have h := circleMap_mem_sphere w hr.le θ
    rw [mem_sphere_iff_norm] at h
    have h' := norm_sub_norm_le (circleMap w r θ) w
    linarith
  have hlo (a : ℂ) : -B ≤ meanKernel w r a := by
    have h := norm_truncatedLogKernel hmi (min_le_left 1 r) (le_refl ‖w‖) a
    have hd : 0 < max 1 ‖a‖ := lt_max_of_lt_left zero_lt_one
    rw [meanKernel, Real.log_div (lt_max_of_lt_left hr).ne' hd.ne']
    have h' := (abs_le.mp h).1
    unfold truncatedLogKernel at h'
    have he := Real.log_le_log (lt_max_of_lt_left hmi) (max_le_max_right ‖w-a‖ (min_le_right 1 r))
    linarith
  have hfi (a : ℂ) : Integrable (fun θ => F θ a) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (rawKernel_circleIntegrable w a r)
  have hmean (a : ℂ) : ∫ θ, F θ a ∂ν = T * meanKernel w r a := by
    have h := single_pole_mean w a hr
    rw [circleAverage, intervalIntegral.integral_of_le hT.le, smul_eq_mul] at h
    change T⁻¹ * (∫ θ, F θ a ∂ν) = _ at h
    field_simp at h
    linarith
  have hm : Measurable (Function.uncurry F) := by dsimp [F, rawKernel, Function.uncurry]; fun_prop
  have hprod : Integrable (Function.uncurry F) (ν.prod (μ : Measure ℂ)) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hfi, ?_⟩
    apply (integrable_const (2*C*T + T*B)).mono' hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    apply ae_of_all
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    calc
      _ ≤ ∫ θ, 2*C - F θ a ∂ν := by
        apply integral_mono (hfi a).norm ((integrable_const _).sub (hfi a))
        intro θ
        change ‖F θ a‖ ≤ 2*C - F θ a
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hup θ a]
      _ = 2*C*T - T * meanKernel w r a := by
        rw [integral_sub (integrable_const _) (hfi a), integral_const, hmean, smul_eq_mul]
        rw [show ν.real univ = T by
          rw [show ν = volume.restrict (Ioc 0 T) from rfl, measureReal_restrict_apply_univ,
            Real.volume_real_Ioc_of_le hT.le, sub_zero]]
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hlo a) hT.le]
  exact hprod

/-- Every Jensen circle mean is an integral of the normalized potential,
even if the input measure has no logarithmic moment at infinity. -/
theorem circleAverage_normalizedPotential (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    CircleIntegrable (normalizedPotential μ) w r ∧
    circleAverage (normalizedPotential μ) w r = ∫ a, meanKernel w r a ∂μ := by
  let T := 2*Real.pi
  have hT : 0 < T := Real.two_pi_pos
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let F (θ : ℝ) (a : ℂ) := rawKernel (circleMap w r θ) a
  have hmean (a : ℂ) : ∫ θ, F θ a ∂ν = T * meanKernel w r a := by
    have h := single_pole_mean w a hr
    rw [circleAverage, intervalIntegral.integral_of_le hT.le, smul_eq_mul] at h
    change T⁻¹ * (∫ θ, F θ a ∂ν) = _ at h
    field_simp at h
    linarith
  have hprod : Integrable (Function.uncurry F) (ν.prod (μ : Measure ℂ)) :=
    circle_logKernel_integrable μ w hr
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hprod.integral_prod_left, ?_⟩
  rw [circleAverage, intervalIntegral.integral_of_le hT.le, smul_eq_mul]
  change T⁻¹ * (∫ θ, ∫ a, F θ a ∂(μ : Measure ℂ) ∂ν) = _
  rw [integral_integral_swap hprod, show (fun a => ∫ θ, F θ a ∂ν) = _ from funext hmean,
    integral_const_mul, inv_mul_cancel_left₀ hT.ne']

theorem normalizedPotential_circle_slope (μ : FiniteMeasure ℂ) (w : ℂ) :
    Tendsto (fun r => circleAverage (normalizedPotential μ) w r / Real.log r)
      (𝓝[>] 0) (𝓝 ((μ : Measure ℂ).real {w})) := by
  apply (circle_mean_atom μ w).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with r hr
  rw [(circleAverage_normalizedPotential μ w hr).2]

end ZeroEvolution
