/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferJets
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
open Polynomial Finset MeasureTheory Complex ProbabilityTheory Set
namespace ZeroEvolution

private theorem gaussian_heat_moment {N : ℕ} {h : ℝ} (hh : 0 ≤ h) {j : ℕ} (hj : j ≤ N) :
    let γ := gaussianReal 0 (h/N).toNNReal
    (∫ y : ℝ, (I*y)^j ∂γ) = (heat N (-h) (X^j)).eval 0 := by
  let v := (h/(N:ℝ)).toNNReal
  let γ := gaussianReal 0 v
  have hv : (v:ℝ) = h/N := Real.coe_toNNReal _ (by positivity)
  have hΓ : complexMGF id γ = fun z => Complex.exp ((v:ℂ)*z^2/2) := by
    funext z; simp [γ,complexMGF_id_gaussianReal]
  have hi : (0:ℂ).re ∈ interior (integrableExpSet id γ) := by
    simp [γ, integrableExpSet_id_gaussianReal]
  have hs := iteratedDeriv_complexMGF hi j
  simp only [id_eq, zero_mul, Complex.exp_zero, mul_one] at hs
  have he : (fun z : ℂ => Complex.exp (((-h:ℝ):ℂ)/(2*N)*z^2+0*z)) = fun z => complexMGF id γ (I*z) := by
    funext z
    rw [hΓ]
    simp only [zero_mul, add_zero, mul_pow, I_sq, neg_one_mul, Complex.ofReal_neg]
    change Complex.exp _ = Complex.exp ((↑(v:ℝ):ℂ)*_/2)
    rw [hv, Complex.ofReal_div, Complex.ofReal_natCast]
    congr 1
    ring
  change (∫ y : ℝ, (I*y)^j ∂γ) = _
  rw [← Complex.ofReal_neg, ← heat_power_generating_jet N (-h) 0 j hj, he, iteratedDeriv_comp_const_mul
    (f := complexMGF id γ) (by rw [hΓ]; fun_prop)]
  simp only [mul_zero, hs, mul_pow, integral_const_mul]

/-- The negative-time polynomial is the Gaussian average along the
vertical line through the evaluation point, before taking any limit. -/
theorem heat_vertical_gaussian {N : ℕ} {h : ℝ} (hh : 0 ≤ h) (P : ℂ[X])
    (hp : P.natDegree ≤ N) (w : ℂ) :
    (heat N (-h) P).eval w = ∫ y : ℝ, P.eval (w+I*y) ∂(gaussianReal 0 (h/N).toNNReal) := by
  let γ := gaussianReal 0 (h/(N:ℝ)).toNNReal
  let Q := taylor w P
  have hQ : Q.natDegree < N+1 := by simpa [Q,natDegree_taylor] using Nat.lt_succ_of_le hp
  have he (y : ℝ) : P.eval (w+I*y) = ∑ j ∈ range (N+1), Q.coeff j*(I*y)^j := by
    rw [← eval_eq_sum_range' hQ, taylor_eval, add_comm]
  have hint (j : ℕ) : Integrable (fun y : ℝ => (y:ℂ)^j) γ := by
    have h := integrable_pow_of_mem_interior_integrableExpSet (X := id) (μ := γ)
      (by simp [γ,integrableExpSet_id_gaussianReal]) j
    have he : Integrable (fun y : ℝ => ((y^j : ℝ):ℂ)) γ := h.ofReal
    simpa only [Complex.ofReal_pow] using he
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => by
    simpa only [mul_pow,mul_assoc] using ((hint j).const_mul (I^j)).const_mul (Q.coeff j))]
  rw [← taylor_coeff_zero, taylor_heat, coeff_zero_eq_eval_zero]
  change (heat N (-h) Q).eval 0 = _
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' hQ]
  rw [heat_range_sum, eval_finsetSum]
  apply sum_congr rfl
  intro j hj
  rw [integral_const_mul, heat_C_mul, eval_mul, eval_C, gaussian_heat_moment hh
    (by simpa [Nat.lt_succ_iff] using hj)]

end ZeroEvolution
