/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactOrder
import ZeroEvolution.CanonicalPotential

noncomputable section
open MeasureTheory Set Filter Real Complex
open scoped Topology
namespace ZeroEvolution

/-- The centered Jensen mean at radius r. -/
def centeredRadialMean (μ : FiniteMeasure ℂ) (w : ℂ) (r : ℝ) := ∫ b, meanKernel w r b ∂μ

theorem centeredRadialMean_increment (μ : FiniteMeasure ℂ) (w : ℂ) {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) :
    centeredRadialMean μ w s ≤ centeredRadialMean μ w r + (μ.mass:ℝ)*Real.log (s/r) := by
  have hs0 := hr.trans_le hs
  have h (b : ℂ) : meanKernel w s b ≤ meanKernel w r b + Real.log (s/r) := by
    unfold meanKernel
    have h₁ : 0 < max r ‖w-b‖ := lt_max_of_lt_left hr
    have h₂ : 0 < max s ‖w-b‖ := lt_max_of_lt_left hs0
    have hD : 0 < max 1 ‖b‖ := lt_max_of_lt_left zero_lt_one
    rw [Real.log_div h₂.ne' hD.ne', Real.log_div h₁.ne' hD.ne']
    have he : max s ‖w-b‖ ≤ max r ‖w-b‖ * (s/r) := by
      apply max_le
      · calc s = r*(s/r) := by field_simp
             _ ≤ _ := by gcongr; exact le_max_left ..
      · exact (le_max_right ..).trans (le_mul_of_one_le_right h₁.le ((one_le_div hr).mpr hs))
    have hlog := Real.log_le_log h₂ he
    rw [Real.log_mul h₁.ne' (div_pos hs0 hr).ne'] at hlog
    linarith
  have hI := integral_mono (integrable_meanKernel μ w hs0)
    ((integrable_meanKernel μ w hr).add (integrable_const (Real.log (s/r)))) h
  simp only [Pi.add_apply] at hI
  simpa only [centeredRadialMean, integral_add (integrable_meanKernel μ w hr) (integrable_const _),
    integral_const, smul_eq_mul, FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass] using hI

private def radialErrorUpper (R : ℝ) (w b : ℂ) := min 1 (‖w-b‖/R)

private theorem radialErrorUpper_small (μ : FiniteMeasure ℂ) (w : ℂ) :
    Tendsto (fun R : ℝ => ∫ b, radialErrorUpper R w b ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (μ:Measure ℂ))
      (F := fun R b => radialErrorUpper R w b) (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
      (.of_forall fun R => by apply Measurable.aestronglyMeasurable; unfold radialErrorUpper; fun_prop)
      (by
        filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
        exact .of_forall fun b => by rw [radialErrorUpper,Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact min_le_left ..)
      (integrable_const _) (.of_forall fun b => by
        simpa [radialErrorUpper] using (tendsto_const_nhds (x := (1:ℝ))).min
          (tendsto_const_nhds (x := ‖w-b‖) |>.div_atTop tendsto_id))
  simpa only [integral_zero] using h

private theorem radial_upper_point (w z b : ℂ) {R s : ℝ} (hR : 1 ≤ R) (hs : R ≤ s) (hz : ‖z-w‖ = s) :
    truncatedLogKernel 1 z b ≤ meanKernel w s b + radialErrorUpper R w b := by
  let a := ‖w-b‖
  let M := max s a
  let e := min 1 (a/R)
  have hr := zero_lt_one.trans_le hR
  have hM : 0 < M := lt_max_of_lt_left (hr.trans_le hs)
  have he : 0 ≤ e := by dsimp [e,a]; positivity
  have h₁ : min s a ≤ M*e := by
    dsimp [e]
    rw [mul_min_of_nonneg _ _ hM.le, mul_one]
    apply le_min
    · exact (min_le_left ..).trans (le_max_left ..)
    · apply (min_le_right ..).trans
      rw [← mul_div_assoc, le_div_iff₀ hr]
      nlinarith [mul_le_mul_of_nonneg_right (hs.trans (le_max_left s a)) (norm_nonneg (w-b))]
  have hb : max 1 ‖z-b‖ ≤ M*(1+e) := by
    have hh : s+a = M+min s a := by simpa [M,add_comm] using (max_add_min s a).symm
    have ht : ‖z-b‖ ≤ s+a := by simpa [a, hz] using norm_sub_le_norm_sub_add_norm_sub z w b
    apply max_le
    · nlinarith [hR.trans (hs.trans (le_max_left s a)),mul_nonneg hM.le he]
    · linarith [show M*(1+e) = M+M*e by ring]
  have logh := Real.log_le_log (lt_max_of_lt_left zero_lt_one) hb
  rw [Real.log_mul hM.ne' (by positivity)] at logh
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+e)
  unfold truncatedLogKernel meanKernel
  rw [Real.log_div hM.ne' (lt_max_of_lt_left zero_lt_one).ne']
  change _ ≤ Real.log M - _ + e
  linarith

/-- Uniform upper control on every circle exterior to a sufficiently large radius. -/
theorem canonicalPotential_outer_upper (μ : FiniteMeasure ℂ) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, R ≤ s → ∀ z : ℂ, ‖z-w‖ = s →
      canonicalPotential μ z ≤ ((centeredRadialMean μ w s+ε : ℝ):EReal) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(radialErrorUpper_small μ w).eventually_lt_const hε] with R hR he
  intro s hs z hz
  have hr := zero_lt_one.trans_le hR
  have hi : Integrable (radialErrorUpper R w) (μ:Measure ℂ) := by
    apply (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold radialErrorUpper; fun_prop)
    exact .of_forall fun b => by rw [radialErrorUpper,Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact min_le_left ..
  have hk : Integrable (truncatedLogKernel 1 z) (μ:Measure ℂ) := by
    apply (integrable_const _).mono' (((continuous_truncatedLogKernel zero_lt_one).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact .of_forall (norm_truncatedLogKernel zero_lt_one le_rfl (le_refl ‖z‖))
  have h₀ : canonicalPotential μ z ≤ (regularizedPotential μ 1 z : EReal) := by
    have hp : canonicalPotential μ z ≤ (regularizedPotential μ ((1/2:ℝ)^0) z : EReal) :=
      iInf_le (fun n : ℕ => (regularizedPotential μ ((1/2:ℝ)^n) z : EReal)) 0
    simpa only [pow_zero] using hp
  apply h₀.trans (EReal.coe_le_coe_iff.mpr _)
  have hI := integral_mono hk ((integrable_meanKernel μ w (hr.trans_le hs)).add hi)
    (fun b => radial_upper_point w z b hR hs hz)
  simp only [Pi.add_apply] at hI
  rw [integral_add (integrable_meanKernel μ w (hr.trans_le hs)) hi] at hI
  exact hI.trans (add_le_add le_rfl he.le)

end ZeroEvolution
