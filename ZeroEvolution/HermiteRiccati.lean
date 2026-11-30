/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HermiteZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open Polynomial Complex
namespace ZeroEvolution

theorem hermite_derivative (N j : ℕ) (h : ℝ) :
    (heat N (-h) (X^(j+1))).derivative = C (j+1 : ℂ) * heat N (-h) (X^j) := by
  rw [heat_derivative, derivative_X_pow, heat_C_mul]
  simp

/-- Differential equation for the polynomial of any mode up to the initial degree. -/
theorem hermite_polynomial_ode {N j : ℕ} (hj : j ≤ N) (h : ℝ) :
    let K := heat N (-h) (X^j)
    C ((h:ℂ)/N) * K.derivative.derivative - X*K.derivative + C (j:ℂ)*K = 0 := by
  cases j with
  | zero =>
    simp [heat_of_natDegree_le_one]
  | succ j =>
    dsimp only
    rw [hermite_derivative, derivative_C_mul]
    conv in C (↑(j+1) : ℂ) * heat N _ (X ^ (j+1)) =>
      rw [pow_succ, heat_mul_X _ (by simpa using (show j < N by omega))]
    push_cast
    simp only [neg_div, map_neg, neg_mul]
    ring

/-- Normalized logarithmic derivative of a single heat mode. -/
def hermiteTransform (N : ℕ) (h : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  let K := heat N (-h) (X^j)
  (K.derivative.eval z)/((j:ℂ)*K.eval z)

/-- The exact finite N Riccati equation, with the derivative in the complex target coordinate. -/
theorem hermite_riccati {N j : ℕ} (hj : j ≤ N) (hj₀ : 0 < j) (h : ℝ)
    {z : ℂ} (hz : hermiteValue N h j z ≠ 0) :
    ((h:ℂ)*j/N) * hermiteTransform N h j z ^ 2 +
      ((h:ℂ)/N) * deriv (hermiteTransform N h j) z -
      z*hermiteTransform N h j z + 1 = 0 := by
  let K : ℂ[X] := heat N (-h) (X^j)
  have hK : K.eval z ≠ 0 := hz
  have hj' : (j:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj₀.ne'
  have hN : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ode := congrArg (fun P : ℂ[X] => P.eval z) (hermite_polynomial_ode hj h)
  change (C ((h:ℂ)/N) * K.derivative.derivative - X*K.derivative + C (j:ℂ)*K).eval z = _ at ode
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at ode
  have hd := (K.derivative.hasDerivAt z).div ((K.hasDerivAt z).const_mul (j:ℂ)) (mul_ne_zero hj' hK)
  change HasDerivAt (hermiteTransform N h j) _ z at hd
  rw [hd.deriv]
  change _ * (K.derivative.eval z / ((j:ℂ)*K.eval z))^2 + _*_ - z*(K.derivative.eval z / ((j:ℂ)*K.eval z)) + 1 = 0
  field_simp [hN,hj',hK] at ode ⊢
  linear_combination K.eval z * ode

end ZeroEvolution
