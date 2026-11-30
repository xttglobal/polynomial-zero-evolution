/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

/-- The regularized Laplacian density, normalized with respect to planar area. -/
def logLaplacianKernel (ε : ℝ) (z : ℂ) : ℝ := 2*ε^2/(ε^2 + ‖z‖^2)^2

private theorem kernel_one :
    logLaplacianKernel 1 = fun z : ℂ => 2/(1+‖z‖^2)^2 := by
  funext z
  simp [logLaplacianKernel]

private theorem kernel_ray_integral :
    IntegrableOn (fun r : ℝ => r * (2/(1+r^2)^2)) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), r * (2/(1+r^2)^2)) = 1 := by
  let g (r : ℝ) := -(1+r^2)⁻¹
  have hdiff (r : ℝ) : HasDerivAt g (r * (2/(1+r^2)^2)) r := by
    have h₀ : 1+r^2 ≠ 0 := by positivity
    have h : HasDerivAt (fun t : ℝ => 1+t^2) (2*r) r := by
      simpa using ((hasDerivAt_id r).pow 2).const_add 1
    have hh : HasDerivAt g (-(-(2*r)/(1+r^2)^2)) r := (h.inv h₀).neg
    convert hh using 1
    ring
  have hpos (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ r * (2/(1+r^2)^2) :=
    mul_nonneg hr.le (by positivity)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hl : Tendsto (fun r : ℝ => 1+r^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide))
    simpa [g, Function.comp_def] using (tendsto_inv_atTop_zero.comp hl).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hdiff r) hpos hlim, by
    simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hdiff r) hpos hlim⟩

theorem logLaplacianKernel_one_integrable : Integrable (logLaplacianKernel 1) volume := by
  have h := (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun r : ℝ => 2/(1+r^2)^2)).mpr
  rw [kernel_one]
  apply h
  simpa [Complex.finrank_real_complex, smul_eq_mul] using kernel_ray_integral.1

theorem integral_logLaplacianKernel_one : ∫ z : ℂ, logLaplacianKernel 1 z = 2*π := by
  simp only [logLaplacianKernel, one_pow, mul_one]
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) (fun r : ℝ => 2/(1+r^2)^2)]
  have hmass : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by simp [Measure.real]
  simp [Complex.finrank_real_complex, smul_eq_mul, hmass, kernel_ray_integral.2]

theorem integral_logLaplacianKernel_scale {ε : ℝ} (he : 0 < ε) (f : ℂ → ℝ) :
    (∫ z, f z * logLaplacianKernel ε z) = ∫ z, f (ε • z) * logLaplacianKernel 1 z := by
  have hscale (z : ℂ) : ε^2 * logLaplacianKernel ε (ε • z) = logLaplacianKernel 1 z := by
    simp only [logLaplacianKernel, norm_smul, Real.norm_eq_abs, abs_of_pos he, one_pow, mul_one]
    have h₀ : ε^2 + (ε*‖z‖)^2 = ε^2*(1+‖z‖^2) := by ring
    rw [h₀]
    field_simp
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z => f z * logLaplacianKernel ε z) ε (hR := he.le)
  simp only [Complex.finrank_real_complex, smul_eq_mul] at h
  calc _ = ε^2 * (∫ z, f (ε • z) * logLaplacianKernel ε (ε • z)) := by
              rw [h]; field_simp
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [← hscale z]
      ring

/-- As the regularization radius decreases, the Laplacian converges to a point charge
of mass 2π, tested against any bounded continuous function. -/
theorem logLaplacianKernel_tendsto (f : ℂ →ᵇ ℝ) {ε : ℕ → ℝ}
    (hp : ∀ n, 0 < ε n) (hc : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, f z * logLaplacianKernel (ε n) z) atTop (𝓝 (2*π*f 0)) := by
  have hk : Continuous (logLaplacianKernel 1) := by
    rw [kernel_one]
    exact continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
      (fun _ => pow_ne_zero _ (by positivity))
  have lim := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
    (F := fun n (z : ℂ) => f (ε n • z) * logLaplacianKernel 1 z)
    (f := fun z : ℂ => f 0 * logLaplacianKernel 1 z)
    (fun z : ℂ => ‖f‖ * logLaplacianKernel 1 z)
    (fun n => ((f.continuous.comp (continuous_const_smul _)).mul hk).aestronglyMeasurable)
    (logLaplacianKernel_one_integrable.const_mul _) (fun n => ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ logLaplacianKernel 1 z by
        unfold logLaplacianKernel; positivity)]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (by unfold logLaplacianKernel; positivity))
    (ae_of_all _ fun z => by
      have hz : Tendsto (fun n => ε n • z) atTop (𝓝 0) := by simpa using hc.smul_const z
      exact ((f.continuous.tendsto 0).comp hz).mul_const _)
  simp_rw [integral_logLaplacianKernel_scale (hp _) f]
  rw [integral_const_mul, integral_logLaplacianKernel_one, mul_comm (f 0)] at lim
  exact lim

end ZeroEvolution
