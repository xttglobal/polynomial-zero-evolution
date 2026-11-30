/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransfer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Polynomial Finset Complex
namespace ZeroEvolution

/-- Finite binomial exponential before the translation by −1. Its jth
derivative at zero is the jth Fourier moment of the angular weight. -/
def binomialExponential (m : ℕ) : ℂ[X] :=
  ∑ j ∈ range (m+1), monomial j (binomialFunctional m (X^j) / (j.factorial : ℂ))

theorem binomialExponential_coeff (m j : ℕ) :
    (binomialExponential m).coeff j = binomialFunctional m (X^j) / (j.factorial : ℂ) := by
  by_cases hj : j ≤ m
  · simp [binomialExponential, finsetSum_coeff, coeff_monomial, hj, Nat.lt_succ_iff]
  · simp [binomialExponential, finsetSum_coeff, coeff_monomial, binomialFunctional_X_pow,
      hj, Nat.lt_succ_iff]

private theorem binomialMoment_step (m j : ℕ) :
    (m+j+1:ℂ)*binomialFunctional m (X^(j+1)) =
      ((m:ℂ)-j)*binomialFunctional m (X^j) := by
  rw [binomialFunctional_X_pow, binomialFunctional_X_pow]
  by_cases hj : j < m
  · rw [if_pos (show j+1 ≤ m by omega), if_pos hj.le]
    have h := Nat.choose_succ_right_eq (2*m) (m-(j+1))
    rw [show m-(j+1)+1=m-j by omega, show 2*m-(m-(j+1))=m+j+1 by omega] at h
    have hc : ((2*m).choose (m-j):ℂ)*((m:ℂ)-j) =
        ((2*m).choose (m-(j+1)):ℂ)*((m:ℂ)+j+1) := by
      rw [← Nat.cast_sub hj.le]
      exact_mod_cast (show ((2*m).choose (m-j):ℕ)*(m-j) =
        (2*m).choose (m-(j+1))*(m+j+1) from h)
    linear_combination -(1/(m.centralBinom:ℂ))*hc
  · by_cases he : j=m
    · subst j; simp
    · simp [show ¬j≤m by omega, show ¬j+1≤m by omega]

theorem binomialExponential_coeff_step (m j : ℕ) :
    (j+1:ℂ)*(m+j+1)*(binomialExponential m).coeff (j+1) =
      ((m:ℂ)-j)*(binomialExponential m).coeff j := by
  simp only [binomialExponential_coeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hj : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  have hfac : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  field_simp
  linear_combination (binomialMoment_step m j)

/-- The exact Kummer differential equation for the finite binomial exponential. -/
theorem binomialExponential_ode (m : ℕ) :
    let H := binomialExponential m
    X*H.derivative.derivative + (C (m+1:ℂ)+X)*H.derivative = C (m:ℂ)*H := by
  dsimp only
  ext j
  rw [add_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul]
  cases j with
  | zero =>
    simpa [coeff_derivative] using binomialExponential_coeff_step m 0
  | succ j =>
    simp only [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    have hs := binomialExponential_coeff_step m (j+1)
    push_cast at hs
    linear_combination hs

/-- Removing the linear translation and the quadratic saddle cost gives the
entire factor whose exponential type is needed in the disk comparison. -/
def correctedSymbol (m : ℕ) (v : ℂ) :=
  Complex.exp (v^2/m-v) * (binomialExponential m).eval v

theorem correctedSymbol_zero (m : ℕ) : correctedSymbol m 0 = 1 := by
  have h₀ : binomialFunctional m 1 = 1 := by
    simpa [Nat.centralBinom_eq_two_mul_choose,
      Nat.choose_ne_zero (show m ≤ 2*m by omega)] using binomialFunctional_X_pow m 0
  simp [correctedSymbol, ← coeff_zero_eq_eval_zero, binomialExponential_coeff, h₀]

private theorem catDerivative (m : ℕ) (v : ℂ) :
    HasDerivAt (fun z : ℂ => z^2/m-z) (2*v/m-1) v := by
  convert! (((hasDerivAt_id v).pow 2).div_const (m:ℂ)).sub (hasDerivAt_id v) using 1 <;> simp

private theorem symbol_deriv (m : ℕ) (v : ℂ) :
    deriv (correctedSymbol m) v = Complex.exp (v^2/m-v) *
      ((2*v/m-1)*(binomialExponential m).eval v + (binomialExponential m).derivative.eval v) := by
  change deriv (fun z : ℂ => Complex.exp (z^2/m-z)*(binomialExponential m).eval z) v = _
  rw [(((catDerivative m v).cexp).fun_mul ((binomialExponential m).hasDerivAt v)).deriv]
  ring

private theorem symbol_deriv_two (m : ℕ) (v : ℂ) :
    deriv (deriv (correctedSymbol m)) v = Complex.exp (v^2/m-v) *
      (((2*v/m-1)^2+2/m)*(binomialExponential m).eval v +
       2*(2*v/m-1)*(binomialExponential m).derivative.eval v +
       (binomialExponential m).derivative.derivative.eval v) := by
  let H := binomialExponential m
  have hb : HasDerivAt (fun z : ℂ => 2*z/m-1) (2/m) v := by
    convert! ((((hasDerivAt_id v).const_mul 2).div_const (m:ℂ)).sub_const 1) using 1 <;> simp
  rw [show deriv (correctedSymbol m) = _ from funext (symbol_deriv m)]
  rw [(((catDerivative m v).cexp).fun_mul ((hb.fun_mul (H.hasDerivAt v)).fun_add
      (H.derivative.hasDerivAt v))).deriv]
  dsimp [H]
  ring

/-- The quadratic correction cancels the coefficient of v in the zeroth
order term. This identity is valid at all complex v. -/
theorem correctedSymbol_ode {m : ℕ} (hm : m ≠ 0) (v : ℂ) :
    v * deriv (deriv (correctedSymbol m)) v +
      ((m:ℂ)+1+3*v-4*v^2/m)*deriv (correctedSymbol m) v +
      (1-4*v/m-6*v^2/m+4*v^3/(m:ℂ)^2)*correctedSymbol m v = 0 := by
  have h := congrArg (fun P : ℂ[X] => P.eval v) (binomialExponential_ode m)
  simp only [eval_add, eval_mul, eval_X, eval_C] at h
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  rw [symbol_deriv_two, symbol_deriv, correctedSymbol]
  generalize Complex.exp (v^2/m-v) = e
  field_simp
  linear_combination (m:ℂ)^2 * e * h

end ZeroEvolution
