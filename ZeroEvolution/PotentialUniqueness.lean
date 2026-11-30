/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.RieszIdentity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! Normalized planar logarithmic potentials determine their finite source measures. -/
noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Laplacian NNReal

namespace ZeroEvolution

/-- Smooth compactly supported real tests determine finite planar measures.
Using their sum as a reference accommodates singular and atomic sources. -/
theorem measure_ext_tests (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ z, ψ z ∂μ) = ∫ z, ψ z ∂ν) : μ = ν := by
  let τ := μ + ν
  haveI : IsFiniteMeasure τ := inferInstanceAs (IsFiniteMeasure (μ + ν))
  have hm : μ ≪ τ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hn : ν ≪ τ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have ht : (fun z ↦ (μ.rnDeriv τ z).toReal) =ᵐ[τ] (fun z ↦ (ν.rnDeriv τ z).toReal) := by
    apply ae_eq_of_integral_contDiff_smul_eq Measure.integrable_toReal_rnDeriv.locallyIntegrable
      Measure.integrable_toReal_rnDeriv.locallyIntegrable
    intro ψ hψ hs
    simp only [smul_eq_mul]
    simp_rw [mul_comm (ψ _), integral_toReal_rnDeriv_mul hm, integral_toReal_rnDeriv_mul hn]
    exact h ψ hψ hs
  have he : μ.rnDeriv τ =ᵐ[τ] ν.rnDeriv τ := by
    filter_upwards [ht, μ.rnDeriv_lt_top τ, ν.rnDeriv_lt_top τ] with z hz hm' hn'
    exact (ENNReal.toReal_eq_toReal_iff' hm'.ne hn'.ne).mp hz
  calc
    μ = τ.withDensity (μ.rnDeriv τ) := (μ.withDensity_rnDeriv_eq τ hm).symm
    _ = τ.withDensity (ν.rnDeriv τ) := withDensity_congr_ae he
    _ = ν := ν.withDensity_rnDeriv_eq τ hn

theorem integrable_potential_test (μ : FiniteMeasure ℂ) {g : ℂ → ℝ}
    (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun z ↦ normalizedPotential μ z * g z) := by
  have hi := (integrable_normalizedKernel_test (μ : Measure ℂ) hg hs).integral_prod_left
  simpa only [integral_mul_const, normalizedPotential] using hi

/-- Adding a constant to the almost-everywhere potential does not affect its Riesz measure. -/
theorem finiteMeasure_eq_of_normalizedPotential_ae_eq_add (μ ν : FiniteMeasure ℂ) (c : ℝ)
    (h : ∀ᵐ z : ℂ, normalizedPotential μ z = normalizedPotential ν z + c) : μ = ν := by
  apply FiniteMeasure.toMeasure_injective
  apply measure_ext_tests
  intro ψ hψ hs
  have h2 : ContDiff ℝ 2 ψ := contDiff_infty.mp hψ 2
  have hi := integrable_potential_test ν (continuous_test_laplacian h2) (compactSupport_test_laplacian h2 hs)
  have hg := (continuous_test_laplacian h2).integrable_of_hasCompactSupport (μ := volume)
    (compactSupport_test_laplacian h2 hs)
  apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
  rw [← normalizedPotential_riesz_identity μ h2 hs, ← normalizedPotential_riesz_identity ν h2 hs]
  calc
    _ = ∫ z : ℂ, normalizedPotential ν z * (Δ ψ) z + c * (Δ ψ) z := by
      apply integral_congr_ae
      filter_upwards [h] with z hz
      rw [hz, add_mul]
    _ = _ := by rw [integral_add hi (hg.const_mul c), integral_const_mul,
      integral_test_laplacian_eq_zero h2 hs, mul_zero, add_zero]

/-- The scaled potential comparison determines the scaled measure, including scale zero. -/
theorem finiteMeasure_eq_smul_of_normalizedPotential_ae_eq (μ ν : FiniteMeasure ℂ)
    (a : ℝ≥0) (c : ℝ)
    (h : ∀ᵐ z : ℂ, normalizedPotential μ z = (a:ℝ) * normalizedPotential ν z + c) :
    μ = a • ν := by
  apply finiteMeasure_eq_of_normalizedPotential_ae_eq_add μ (a • ν) c
  simpa only [normalizedPotential, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul] using h

end ZeroEvolution
