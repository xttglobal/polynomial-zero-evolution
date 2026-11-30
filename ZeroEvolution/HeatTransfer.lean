/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatInverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Central

noncomputable section
open Polynomial Finset
namespace ZeroEvolution

/-- The auxiliary derivative at the midpoint. Here x is the midpoint,
d = x - A, and the heat target is x + d. -/
def auxiliaryDerivative (m : ℕ) (x d : ℂ) (P : ℂ[X]) : ℂ :=
  ((macDerivative m ((X-C (x-d))^(2*m) * P)).eval x) / (m.centralBinom * d^m)

/-- The binomial functional on the affine variable parametrizing the Cauchy
circle. Its kth moment is the ratio of two binomial coefficients. -/
def binomialFunctional (m : ℕ) (F : ℂ[X]) : ℂ :=
  (((1+X)^(2*m)*F).coeff m) / m.centralBinom

theorem macDerivative_eval_taylor (m : ℕ) (P : ℂ[X]) (x : ℂ) :
    (macDerivative m P).eval x = (taylor x P).coeff m := by
  rw [taylor_coeff, macDerivative, ← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul, C_eq_natCast, Nat.factorial_ne_zero]

/-- Exact finite change of variable from the mth derivative of the augmented
polynomial to a middle coefficient. -/
theorem auxiliaryDerivative_eq_binomial (m : ℕ) (x d : ℂ) (hd : d ≠ 0) (P : ℂ[X]) :
    auxiliaryDerivative m x d P = binomialFunctional m (P.comp (C d * X + C x)) := by
  let F : ℂ[X] := (X-C (x-d))^(2*m)*P
  have idp : (taylor x F).comp (C d * X) =
      C (d^(2*m)) * ((1+X)^(2*m)*P.comp (C d * X + C x)) := by
    simp only [F, taylor_apply, comp_assoc, add_comp, X_comp, C_comp, mul_comp, pow_comp,
      sub_comp, map_sub]
    rw [show C d * X + C x - (C x - C d) = C d*(1+X) by ring, mul_pow, map_pow]
    ring
  have hc := congrArg (fun Q : ℂ[X] => Q.coeff m) idp
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at hc
  unfold auxiliaryDerivative binomialFunctional
  rw [macDerivative_eval_taylor]
  change (taylor x F).coeff m / _ = _
  have hc₀ : (m.centralBinom : ℂ) ≠ 0 := by exact_mod_cast m.centralBinom_pos.ne'
  field_simp
  rw [show d^(2*m) = d^m * d^m by rw [two_mul, pow_add]] at hc
  apply mul_right_cancel₀ (pow_ne_zero m hd)
  linear_combination hc

/-- Coefficients of the angular part of the finite symbol, in the Taylor
basis at the heat target. -/
def auxiliaryMoment (m j : ℕ) : ℂ := binomialFunctional m ((X-1)^j)

theorem binomialFunctional_affine (m : ℕ) (x d : ℂ) (P : ℂ[X]) :
    binomialFunctional m (P.comp (C d*X + C x)) =
    ∑ j ∈ range (P.natDegree+1), (taylor (x+d) P).coeff j * d^j * auxiliaryMoment m j := by
  let Q := taylor (x+d) P
  have e : P.comp (C d*X+C x) = Q.comp (C d*(X-1)) := by
    dsimp [Q, taylor_apply]
    rw [comp_assoc, add_comp, X_comp, C_comp, map_add]
    congr 1
    ring
  rw [e, binomialFunctional]
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [show Q.natDegree = P.natDegree from natDegree_taylor ..]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow,
    mul_sum, finsetSum_coeff, sum_div]
  apply sum_congr rfl
  intro j _
  have eqp : (1+X)^(2*m) * (C (Q.coeff j) * (C (d^j) * (X-1)^j)) =
      C (Q.coeff j * d^j) * ((1+X)^(2*m)*(X-1)^j) := by rw [map_mul]; ring
  rw [eqp, coeff_C_mul]
  unfold auxiliaryMoment binomialFunctional
  ring

theorem auxiliaryDerivative_taylor (m : ℕ) (x d : ℂ) (hd : d ≠ 0) (P : ℂ[X]) :
    auxiliaryDerivative m x d P = ∑ j ∈ range (P.natDegree+1),
      (taylor (x+d) P).coeff j * d^j * auxiliaryMoment m j :=
  (auxiliaryDerivative_eq_binomial m x d hd P).trans (binomialFunctional_affine ..)

/-- Fourier moments before translating the finite angular distribution by −1.
The binomial coefficient is zero for modes larger than m. -/
theorem binomialFunctional_X_pow (m k : ℕ) :
    binomialFunctional m (X^k) =
      (if k ≤ m then ((2*m).choose (m-k) : ℂ) else 0) / m.centralBinom := by
  unfold binomialFunctional
  rw [coeff_mul_X_pow', add_comm (1 : ℂ[X]) X]
  congr 1
  split_ifs with h
  · simpa using (coeff_X_add_C_pow (1 : ℂ) (2*m) (m-k))
  · rfl

theorem auxiliaryDerivative_heat_inverse {N : ℕ} {P : ℂ[X]} (hN : P.natDegree ≤ N)
    (h : ℝ) (m : ℕ) (x d : ℂ) (hd : d ≠ 0) :
    let Q := heat N (-h) P
    auxiliaryDerivative m x d P = ∑ j ∈ range (P.natDegree+1),
      (taylor (x+d) (heat N h Q)).coeff j * d^j * auxiliaryMoment m j := by
  dsimp only
  rw [show heat N h (heat N (-h) P) = P by simpa using heat_inverse (-(h:ℂ)) hN]
  exact auxiliaryDerivative_taylor m x d hd P

private theorem taylor_iterate_derivative (w : ℂ) (Q : ℂ[X]) (k : ℕ) :
    taylor w (derivative^[k] Q) = derivative^[k] (taylor w Q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp [taylor_apply, derivative_comp]

theorem taylor_heat (N : ℕ) (τ w : ℂ) (P : ℂ[X]) :
    taylor w (heat N τ P) = heat N τ (taylor w P) := by
  simp only [heat, map_sum, taylor_mul, taylor_C, taylor_iterate_derivative]

theorem taylor_coeff_heat (N : ℕ) (τ w : ℂ) (Q : ℂ[X]) (j : ℕ) :
    (taylor w (heat N τ Q)).coeff j = ∑ k ∈ range (N/2+1),
      (τ/(2*N))^k/(k.factorial:ℂ) * ((j+2*k).descFactorial (2*k):ℂ) *
        (taylor w Q).coeff (j+2*k) := by
  simp only [heat, map_sum, taylor_mul, taylor_C, finsetSum_coeff, coeff_C_mul,
    taylor_iterate_derivative, coeff_iterate_derivative, nsmul_eq_mul, mul_assoc]

/-- Finite symbol applied directly to the Taylor coefficients of the
heat output. The binomial moment supplies the translated angular factor and
the inner sum supplies the inverse heat exponential. -/
theorem auxiliaryDerivative_heat_symbol {N : ℕ} {P : ℂ[X]} (hN : P.natDegree ≤ N)
    (h : ℝ) (m : ℕ) (x d : ℂ) (hd : d ≠ 0) :
    let Q := heat N (-h) P
    auxiliaryDerivative m x d P = ∑ j ∈ range (P.natDegree+1),
      (∑ k ∈ range (N/2+1), ((h:ℂ)/(2*N))^k / (k.factorial:ℂ) *
        ((j+2*k).descFactorial (2*k):ℂ) * (taylor (x+d) Q).coeff (j+2*k)) *
        d^j * auxiliaryMoment m j := by
  simpa only [taylor_coeff_heat] using auxiliaryDerivative_heat_inverse hN h m x d hd

end ZeroEvolution
