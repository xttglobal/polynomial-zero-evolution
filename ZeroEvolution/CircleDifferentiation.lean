/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace ZeroEvolution.CircleDifferentiation

open Polynomial

/-- The first circle preparation concentrates every surviving zero at the origin. -/
theorem baseline (n k : ℕ) (hk : 0 < k) :
    derivative^[k] ((X : ℂ[X]) ^ n - 1) =
      C (n.descFactorial k : ℂ) * X ^ (n-k) := by
  rw [iterate_derivative_sub, iterate_derivative_one hk, sub_zero,
      iterate_derivative_X_pow_eq_C_mul]

/-- The two simple grids in §6 may be rotated and dilated independently. -/
noncomputable def gridPair (j d : ℕ) (a b : ℂ) : ℂ[X] := (X^j-C a)*(X^d-C b)

/-- After the low mode disappears, the polynomial factors into a monomial and one grid. -/
theorem gridPair_derivative (j d k : ℕ) (a b : ℂ) (hd : d < k) (hk : k ≤ j) :
    derivative^[k] (gridPair j d a b) =
      C ((j+d).descFactorial k : ℂ) * X^(j-k) *
      (X^d - C (b * (j.descFactorial k : ℂ) / ((j+d).descFactorial k : ℂ))) := by
  have hn : ((j+d).descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ j+d)).ne'
  have he : gridPair j d a b = X^(j+d) - C b * X^j - C a * X^d + C (a*b) := by
    simp only [gridPair, pow_add, map_mul]
    ring
  rw [he, iterate_map_add, iterate_derivative_sub, iterate_derivative_sub,
    iterate_derivative_C (by omega : 0 < k), add_zero, iterate_derivative_C_mul,
    iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
    iterate_derivative_X_pow_eq_C_mul, iterate_derivative_X_pow_eq_C_mul,
    Nat.descFactorial_of_lt hd]
  simp only [Nat.cast_zero, map_zero, zero_mul, mul_zero, sub_zero]
  rw [show j+d-k = (j-k)+d by omega, pow_add, mul_sub]
  have hc : C ((j+d).descFactorial k : ℂ) *
      C (b * (j.descFactorial k : ℂ) / ((j+d).descFactorial k : ℂ)) =
      C b * C (j.descFactorial k : ℂ) := by
    rw [← map_mul, ← map_mul]
    congr 1
    field_simp
  linear_combination X^(j-k) * hc

theorem gridPair_derivative_roots (j d k : ℕ) (a b : ℂ)
    (hd0 : 0 < d) (hd : d < k) (hk : k ≤ j) :
    (derivative^[k] (gridPair j d a b)).roots =
      (j-k) • ({0} : Multiset ℂ) +
        nthRoots d (b * (j.descFactorial k : ℂ) / ((j+d).descFactorial k : ℂ)) := by
  rw [gridPair_derivative j d k a b hd hk, mul_assoc, roots_C_mul,
    roots_mul, roots_X_pow]
  · rfl
  · exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_pow_sub_C_ne_zero hd0 _)
  · exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ j+d)).ne'

end ZeroEvolution.CircleDifferentiation
