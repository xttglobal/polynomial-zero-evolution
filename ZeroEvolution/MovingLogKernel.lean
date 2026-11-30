/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.GridMeasures
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Set Filter MeasureTheory Complex Real
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

/-- Bounded continuous log-distance test used on separated targets and poles. -/
def clippedLog {δ : ℝ} (hd : 0 < δ) (B : ℝ) (z : ℂ) : ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun b => Real.log (max δ (min B ‖z-b‖))) (by
      apply Continuous.log (by fun_prop)
      exact fun _ => (lt_max_of_lt_left hd).ne')
    (max |Real.log δ| |Real.log (max δ B)|) (fun b => by
      rw [Real.norm_eq_abs, abs_le]
      have hl := Real.log_le_log hd (le_max_left δ (min B ‖z-b‖))
      have hu := Real.log_le_log (lt_max_of_lt_left hd) (max_le_max_left δ (min_le_left B ‖z-b‖))
      exact ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans hl),
        hu.trans ((le_abs_self _).trans (le_max_right ..))⟩)

private theorem log_lipschitz_above {δ a b : ℝ} (hd : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |Real.log a-Real.log b| ≤ δ⁻¹ * |a-b| := by
  apply (convex_Ici δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun x => x⁻¹) _ _ hb ha
  · exact fun x hx => (Real.hasDerivAt_log (hd.trans_le hx).ne').hasDerivWithinAt
  · intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hd.le.trans hx))]
    exact inv_anti₀ hd hx

theorem clippedLog_target_bound {δ : ℝ} (hd : 0 < δ) (B : ℝ) (z w b : ℂ) :
    ‖clippedLog hd B z b - clippedLog hd B w b‖ ≤ δ⁻¹ * ‖z-w‖ := by
  apply (log_lipschitz_above hd (le_max_left ..) (le_max_left ..)).trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
  have h₁ := abs_max_sub_max_le_max δ (min B ‖z-b‖) δ (min B ‖w-b‖)
  have h₂ := abs_min_sub_min_le_max B ‖z-b‖ B ‖w-b‖
  have h₃ := abs_norm_sub_norm_le (z-b) (w-b)
  simp at h₁ h₂
  exact h₁.trans (h₂.trans (by simpa using h₃))

/-- Weak convergence permits a simultaneous motion of the target. The
estimate uses only the total masses, without a moment assumption. -/
theorem clippedLog_joint_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ} (hμ : Tendsto μs l (𝓝 μ))
    {zs : ι → ℂ} {z : ℂ} (hz : Tendsto zs l (𝓝 z)) {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    Tendsto (fun i => ∫ b, clippedLog hd B (zs i) b ∂(μs i : Measure ℂ)) l
      (𝓝 (∫ b, clippedLog hd B z b ∂(μ : Measure ℂ))) := by
  have hfix := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (clippedLog hd B z)
  have herr : Tendsto (fun i => (∫ b, clippedLog hd B (zs i) b ∂(μs i : Measure ℂ)) -
      ∫ b, clippedLog hd B z b ∂(μs i : Measure ℂ)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h₀ : Tendsto (fun i => δ⁻¹ * ‖zs i-z‖ * ((μs i).mass:ℝ)) l (𝓝 0) := by
      simpa using ((hz.sub_const z).norm.const_mul δ⁻¹).mul
        (NNReal.continuous_coe.continuousAt.tendsto.comp hμ.mass)
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h₀
    apply Eventually.of_forall
    intro i
    rw [← integral_sub ((clippedLog hd B (zs i)).integrable _) ((clippedLog hd B z).integrable _)]
    exact norm_integral_le_of_norm_le_const (.of_forall (clippedLog_target_bound hd B (zs i) z))
  simpa using herr.add hfix

end ZeroEvolution
