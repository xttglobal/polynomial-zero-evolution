/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Heat
import Mathlib.Analysis.Calculus.Deriv.Inv
noncomputable section
open Polynomial Finset
namespace ZeroEvolution

private def weight (N : ℕ) (τ : ℂ) (j : ℕ) : ℂ := (τ/(2*N))^j / j.factorial

private theorem weight_succ (N : ℕ) (τ : ℂ) (j : ℕ) :
    weight N τ (j+1) * (2*(j+1) : ℕ) = τ/N * weight N τ j := by
  unfold weight
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  by_cases hn : N = 0
  · simp [hn]
  · field_simp

theorem heat_derivative (N : ℕ) (τ : ℂ) (P : ℂ[X]) :
    (heat N τ P).derivative = heat N τ P.derivative := by
  unfold heat
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  rw [derivative_C_mul, ← Function.iterate_succ_apply' (derivative (R := ℂ)) (2*j) P, Function.iterate_succ_apply]

theorem heat_C_mul (N : ℕ) (τ c : ℂ) (P : ℂ[X]) :
    heat N τ (C c * P) = C c * heat N τ P := by
  unfold heat
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [iterate_derivative_C_mul, mul_left_comm]

theorem heat_mul_X {N : ℕ} (τ : ℂ) {P : ℂ[X]} (hp : P.natDegree < N) :
    heat N τ (P * X) = heat N τ P * X + C (τ/N) * (heat N τ P).derivative := by
  rw [heat_derivative]
  simp only [heat, iterate_derivative_mul_X, mul_add, sum_add_distrib, ← mul_assoc,
    ← sum_mul]
  congr 1
  let m := N/2
  change (∑ j ∈ range (m+1), C (weight N τ j) * ((2*j) • derivative^[2*j-1] P)) =
    C (τ/N) * ∑ j ∈ range (m+1), C (weight N τ j) * derivative^[2*j] P.derivative
  have hz : derivative^[2*m] P.derivative = 0 := by
    rw [← Function.iterate_succ_apply (derivative (R := ℂ)) (2*m) P]
    apply iterate_derivative_eq_zero
    dsimp [m]
    omega
  rw [sum_range_succ', sum_range_succ, mul_add, hz]
  simp only [Nat.mul_zero, zero_smul, mul_zero, add_zero, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [show 2*(j+1)-1=2*j+1 by omega, Function.iterate_succ_apply, nsmul_eq_mul,
    ← C_eq_natCast, ← mul_assoc, ← map_mul, weight_succ, map_mul, mul_assoc]

/-- The Hermite recurrence of §6 with the original heat normalization N. -/
theorem heat_power_recurrence {N j : ℕ} (hj : j+1 < N) (h : ℝ) :
    heat N (-h) (X^(j+2)) = X * heat N (-h) (X^(j+1)) -
      C ((h : ℂ)*(j+1)/N) * heat N (-h) (X^j) := by
  rw [pow_succ X (j+1), heat_mul_X _ (by simpa using hj), heat_derivative, derivative_X_pow,
    heat_C_mul]
  simp only [Nat.add_sub_cancel, Nat.cast_succ, map_neg, neg_div]
  have he : C ((h:ℂ)/N) * C ((j:ℂ)+1) = (C (h*(j+1)/N : ℂ) : ℂ[X]) := by
    rw [← map_mul]
    congr 1
    ring
  linear_combination -(heat N (-h) (X^j)) * he

end ZeroEvolution
