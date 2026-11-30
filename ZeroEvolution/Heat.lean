/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Measures
import Mathlib.Algebra.BigOperators.Field

noncomputable section
open Polynomial Finset MeasureTheory Filter
open scoped Topology
namespace ZeroEvolution

/-- Finite exponential of the second derivative on polynomials of degree at most N. -/
def heat (N : ℕ) (τ : ℂ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ range (N / 2 + 1),
    C ((τ / (2 * N)) ^ j / (j.factorial : ℂ)) * derivative^[2*j] P

@[simp] theorem heat_zero (N : ℕ) (P : ℂ[X]) : heat N 0 P = P := by
  rw [heat, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

/-- At time zero the heat law is `μ` itself. -/
theorem heat_zero_limit {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (h : Prepares P μ) :
    Tendsto (fun N => zeroMeasure N (heat N 0 (P N))) atTop (𝓝 μ) := by
  simpa using h.2

theorem heat_coeff_of_natDegree_le (N : ℕ) {m : ℕ} {P : ℂ[X]} (h : P.natDegree ≤ m) (τ : ℂ) :
    (heat N τ P).coeff m = P.coeff m := by
  rw [heat, finset_sum_coeff, sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [coeff_C_mul, coeff_iterate_derivative, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  · simp

theorem heat_coeff_top {N : ℕ} {P : ℂ[X]} (h : P.natDegree ≤ N) (τ : ℂ) :
    (heat N τ P).coeff N = P.coeff N := heat_coeff_of_natDegree_le N h τ

theorem heat_natDegree_preserved (N : ℕ) (P : ℂ[X]) (τ : ℂ) :
    (heat N τ P).natDegree = P.natDegree := by
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative P _).trans (Nat.sub_le ..))
  · by_cases hp : P = 0
    · simp [hp]
    · apply le_natDegree_of_ne_zero
      rw [heat_coeff_of_natDegree_le N le_rfl, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hp

theorem heat_ne_zero (N : ℕ) {P : ℂ[X]} (hp : P ≠ 0) (τ : ℂ) : heat N τ P ≠ 0 := by
  intro he
  have hc := heat_coeff_of_natDegree_le N (P := P) le_rfl τ
  rw [he, coeff_zero, coeff_natDegree] at hc
  exact leadingCoeff_ne_zero.mpr hp hc.symm

theorem heat_natDegree {N : ℕ} {P : ℂ[X]} (h : P.natDegree = N) (τ : ℂ) :
    (heat N τ P).natDegree = N := (heat_natDegree_preserved N P τ).trans h

end ZeroEvolution
