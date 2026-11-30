/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Measures
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open Polynomial MeasureTheory Real
namespace ZeroEvolution

theorem counting_integral_data (f : ℂ → ℝ) (s : Multiset ℂ) :
    Integrable f (counting s : Measure ℂ) ∧
      ∫ b, f b ∂(counting s) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons a s ih =>
    have ha : Integrable f (point a : Measure ℂ) := integrable_dirac (by simp)
    simp only [counting, Multiset.map_cons, Multiset.sum_cons]
    change Integrable f ((point a + counting s : FiniteMeasure ℂ) : Measure ℂ) ∧
      (∫ b, f b ∂((point a + counting s : FiniteMeasure ℂ) : Measure ℂ)) = _
    rw [FiniteMeasure.toMeasure_add, integral_add_measure ha ih.1, ih.2]
    exact ⟨ha.add_measure ih.1, by simp [point]⟩

private theorem log_norm_root_product (s : Multiset ℂ) (z : ℂ)
    (h : (s.map (z - ·)).prod ≠ 0) :
    log ‖(s.map (z - ·)).prod‖ =
      (s.map (fun b ↦ log ‖z - b‖ - log (max 1 ‖b‖))).sum +
      (s.map (fun b ↦ log (max 1 ‖b‖))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at h
    obtain ⟨ha, hs⟩ := mul_ne_zero_iff.mp h
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul,
      log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hs), ih hs]
    ring

/-- Off the roots, the normalized potential of the zero measure is a logarithm
of the polynomial, with its leading coefficient and the normalization at
infinity subtracted. Both sums count algebraic multiplicity. -/
theorem polynomialPotential_of_notMem_roots (N : ℕ) (P : ℂ[X]) (hP : P ≠ 0)
    (z : ℂ) (hz : z ∉ P.roots) :
    ∫ b, (log ‖z - b‖ - log (max 1 ‖b‖)) ∂(zeroMeasure N P) =
      (N : ℝ)⁻¹ * (log ‖P.eval z‖ - log ‖P.leadingCoeff‖ -
        (P.roots.map (fun b ↦ log (max 1 ‖b‖))).sum) := by
  have he := (IsAlgClosed.splits P).eval_eq_prod_roots z
  have hv : P.eval z ≠ 0 := fun h ↦ hz ((mem_roots hP).mpr h)
  rw [he] at hv
  obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hv
  rw [zeroMeasure, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
    (counting_integral_data _ _).2, he, norm_mul,
    log_mul (norm_ne_zero_iff.mpr hl) (norm_ne_zero_iff.mpr hr), log_norm_root_product _ _ hr]
  simp [NNReal.smul_def, smul_eq_mul]

/-- The possible failures of the pointwise factorization form a volume-null
finite set in the plane. -/
theorem polynomialPotential_ae (N : ℕ) (P : ℂ[X]) (hP : P ≠ 0) :
    ∀ᵐ z : ℂ, (∫ b, (log ‖z - b‖ - log (max 1 ‖b‖)) ∂(zeroMeasure N P)) =
      (N : ℝ)⁻¹ * (log ‖P.eval z‖ - log ‖P.leadingCoeff‖ -
        (P.roots.map (fun b ↦ log (max 1 ‖b‖))).sum) := by
  classical
  have hroot : ∀ᵐ z : ℂ, z ∉ P.roots.toFinset := by
    simpa only [ae_iff, not_not, Finset.setOf_mem] using
      P.roots.toFinset.finite_toSet.measure_zero (μ := volume)
  filter_upwards [hroot] with z hz
  exact polynomialPotential_of_notMem_roots N P hP z (by simpa using hz)

end ZeroEvolution
