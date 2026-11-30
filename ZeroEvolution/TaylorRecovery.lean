/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatDisk
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
open Polynomial Metric Finset
namespace ZeroEvolution

/-- High Taylor terms in the translated coordinate, with the first k powers removed. -/
def taylorTail (P : ℂ[X]) (w : ℂ) (k : ℕ) : ℂ[X] := divX^[k] (taylor w P)

/-- Low Taylor terms in the translated coordinate. -/
def taylorLow (P : ℂ[X]) (w : ℂ) (k : ℕ) : ℂ[X] := taylor w P - X^k * taylorTail P w k

theorem taylorTail_coeff (P : ℂ[X]) (w : ℂ) (k i : ℕ) :
    (taylorTail P w k).coeff i = (taylor w P).coeff (i+k) := by
  induction k generalizing i with
  | zero => simp [taylorTail]
  | succ k ih =>
    change (divX^[k+1] (taylor w P)).coeff i = _
    rw [Function.iterate_succ_apply', coeff_divX, ← taylorTail, ih]
    congr 1 <;> omega

theorem taylorLow_coeff (P : ℂ[X]) (w : ℂ) (k i : ℕ) :
    (taylorLow P w k).coeff i = if i < k then (taylor w P).coeff i else 0 := by
  simp only [taylorLow, coeff_sub, coeff_X_pow_mul', taylorTail_coeff]
  by_cases h : k ≤ i
  · simp [h, Nat.not_lt.mpr h, Nat.sub_add_cancel h]
  · simp [h, Nat.lt_of_not_ge h]

theorem taylor_split (P : ℂ[X]) (w z : ℂ) (k : ℕ) :
    P.eval z = (taylorLow P w k).eval (z-w) + (z-w)^k * (taylorTail P w k).eval (z-w) := by
  simp [taylorLow, taylor_eval_sub]

private theorem taylor_derivative (P : ℂ[X]) (w : ℂ) :
    taylor w P.derivative = (taylor w P).derivative := by simp [taylor_apply, derivative_comp]

theorem taylor_macDerivative (P : ℂ[X]) (w : ℂ) (k : ℕ) :
    taylor w (macDerivative k P) = macDerivative k (taylor w P) := by
  have he : taylor w (derivative^[k] P) = derivative^[k] (taylor w P) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [Function.iterate_succ_apply', taylor_derivative, ih]
  simp [macDerivative, he]

/-- Cauchy's coefficient estimate at any center. -/
theorem norm_taylor_coeff_le {P : ℂ[X]} {w : ℂ} {r M : ℝ} (hr : 0 < r)
    (hP : ∀ z ∈ sphere w r, ‖P.eval z‖ ≤ M) (j : ℕ) :
    ‖(taylor w P).coeff j‖ ≤ M / r^j := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    j hr P.differentiable.diffContOnCl hP
  rw [← eval_iterated_derivative] at he
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) (k := j)) P
  change j.factorial • hasseDeriv j P = derivative^[j] P at h
  rw [← h, nsmul_eq_mul] at he
  simp only [eval_mul, eval_natCast, norm_mul, Complex.norm_natCast] at he
  rw [taylor_coeff]
  rw [le_div_iff₀ (by positivity)] at he ⊢
  have hf : 0 < (j.factorial:ℝ) := by positivity
  nlinarith only [he, hf, mul_assoc (j.factorial:ℝ) ‖(hasseDeriv j P).eval w‖ (r^j)]

/-- Every point in the half disk is controlled by the normalized derivative on
the outer circle. This estimate applies to the Taylor quotient even at its center. -/
theorem taylorTail_half_disk {P : ℂ[X]} {w z : ℂ} {k : ℕ} {r M : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) (hz : ‖z-w‖ ≤ r/2)
    (hP : ∀ y ∈ sphere w r, ‖(macDerivative k P).eval y‖ ≤ M) :
    ‖(taylorTail P w k).eval (z-w)‖ ≤ 2*M := by
  have hcoeff (j : ℕ) : ‖(taylorTail P w k).coeff j‖ ≤ M/r^j := by
    have h := norm_taylor_coeff_le hr hP j
    rw [taylor_macDerivative, macDerivative_coeff, norm_mul, Complex.norm_natCast,
      ← taylorTail_coeff] at h
    have hc : 1 ≤ ((j+k).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k ≤ j+k by omega)
    exact (le_mul_of_one_le_left (norm_nonneg _) hc).trans h
  rw [eval_eq_sum_range]
  apply (norm_sum_le ..).trans
  apply le_trans (sum_le_sum (g := fun j => (1/(2:ℝ))^j*M) (fun j _ => ?_))
  · rw [← sum_mul]
    gcongr
    exact sum_geometric_two_le _
  · rw [norm_mul, norm_pow]
    calc
      _ ≤ (M/r^j)*(r/2)^j := by gcongr; exact hcoeff _
      _ = _ := by rw [div_pow, div_pow]; field_simp <;> simp

end ZeroEvolution
