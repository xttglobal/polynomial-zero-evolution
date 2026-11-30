/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.LogLaplacian
import ZeroEvolution.LogPotentialTest
import ZeroEvolution.RieszKernelApprox
import ZeroEvolution.CanonicalPotential

noncomputable section
open Filter MeasureTheory Real Set InnerProductSpace
open scoped Topology Laplacian BoundedContinuousFunction
namespace ZeroEvolution

/-- The logarithmic pole is the fundamental solution with the planar 2π convention. -/
theorem integral_log_laplacian_pole_zero {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hK : HasCompactSupport ψ) :
    (∫ z : ℂ, log ‖z‖ * (Δ ψ) z) = 2*π*ψ 0 := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hb (z : ℂ) : ‖ψ z‖ ≤ max C 0 := by
    by_cases hz : z ∈ tsupport ψ
    · exact (hC z hz).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  let f := BoundedContinuousFunction.ofNormedAddCommGroup ψ hψ.continuous _ hb
  let ε (n : ℕ) := (1/2:ℝ)^n
  have hp (n : ℕ) : 0 < ε n := pow_pos (by norm_num) _
  have hc : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc, Eventually.of_forall hp⟩
  have hleft := (tendsto_smoothLog_test (continuous_test_laplacian hψ)
    (compactSupport_test_laplacian hψ hK)).comp hc'
  have hright := logLaplacianKernel_tendsto f hp hc
  apply tendsto_nhds_unique hleft
  apply hright.congr
  intro n
  exact (integral_smoothLog_laplacian (hp n) hψ hK).symm

theorem laplacian_translate_test (ψ : ℂ → ℝ) (b z : ℂ) :
    (Δ (fun w : ℂ => ψ (w+b))) z = (Δ ψ) (z+b) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]

theorem integral_log_laplacian_pole {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hK : HasCompactSupport ψ) (b : ℂ) :
    (∫ z : ℂ, log ‖z-b‖ * (Δ ψ) z) = 2*π*ψ b := by
  have ht : ContDiff ℝ 2 (fun z : ℂ => ψ (z+b)) :=
    hψ.comp (contDiff_id.add contDiff_const)
  have hk : HasCompactSupport (fun z : ℂ => ψ (z+b)) := hK.comp_homeomorph (Homeomorph.addRight b)
  have h := integral_log_laplacian_pole_zero ht hk
  simp only [laplacian_translate_test, zero_add] at h
  calc _ = ∫ w : ℂ, log ‖w+b-b‖ * (Δ ψ) (w+b) :=
              (integral_add_right_eq_self (fun z : ℂ => log ‖z-b‖ * (Δ ψ) z) b).symm
    _ = _ := by simpa using h

/-- The Riesz measure of the normalized logarithmic potential is the original finite planar
measure. No moment or support bound is imposed on it. -/
theorem normalizedPotential_riesz_identity (μ : FiniteMeasure ℂ) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hK : HasCompactSupport ψ) :
    (∫ z : ℂ, normalizedPotential μ z * (Δ ψ) z) = 2*π * ∫ b, ψ b ∂(μ : Measure ℂ) := by
  rw [normalizedPotential_test_fubini_zero_mean μ (continuous_test_laplacian hψ)
    (compactSupport_test_laplacian hψ hK) (integral_test_laplacian_eq_zero hψ hK)]
  simp_rw [integral_log_laplacian_pole hψ hK]
  rw [integral_const_mul]

end ZeroEvolution
