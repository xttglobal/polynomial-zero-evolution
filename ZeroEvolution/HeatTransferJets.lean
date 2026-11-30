/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferScale
import ZeroEvolution.HermiteZeros
import ZeroEvolution.HeatDisk

noncomputable section
open Complex Polynomial Finset
namespace ZeroEvolution

private def gaussianGenerating (c a z : ℂ) := Complex.exp (c*z^2+a*z)

private theorem gaussian_deriv (c a : ℂ) :
    deriv (gaussianGenerating c a) = fun z => a*gaussianGenerating c a z +
      (2*c)*(z*gaussianGenerating c a z) := by
  funext z
  unfold gaussianGenerating
  have he := (((((hasDerivAt_id z).fun_pow 2).const_mul c).fun_add ((hasDerivAt_id z).const_mul a)).cexp).deriv
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at he
  exact he.trans (by ring)

private theorem gaussian_jet_step (c a : ℂ) (n : ℕ) :
    iteratedDeriv (n+2) (gaussianGenerating c a) 0 =
      a*iteratedDeriv (n+1) (gaussianGenerating c a) 0 +
      2*c*(n+1)*iteratedDeriv n (gaussianGenerating c a) 0 := by
  let G := gaussianGenerating c a
  have hG {j : ℕ} : ContDiff ℂ j G := by change ContDiff ℂ j (fun z : ℂ => Complex.exp (c*z^2+a*z)); fun_prop
  rw [iteratedDeriv_succ', gaussian_deriv]
  change iteratedDeriv (n+1) (fun z => a*G z+(2*c)*(z*G z)) 0 = _
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (f := fun z : ℂ => z) (g := G)
      (by fun_prop) hG.contDiffAt, sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]; ring
  · intro i hi hine
    simp [iteratedDeriv_fun_id_zero, hine]
  · simp

private theorem gaussian_jet_heat (N : ℕ) (h : ℝ) (a : ℂ) (j : ℕ) (hj : j ≤ N) :
    iteratedDeriv j (gaussianGenerating ((h:ℂ)/(2*N)) a) 0 =
      (heat N h (X^j)).eval a := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [gaussianGenerating, heat_of_natDegree_le_one]
    | 1 => rw [iteratedDeriv_one, gaussian_deriv]; simp [gaussianGenerating, heat_of_natDegree_le_one]
    | n+2 =>
      have he := congrArg (fun P : ℂ[X] => P.eval a) (heat_power_recurrence (N := N)
        (j := n) (by omega) (-h))
      simp only [Complex.ofReal_neg, neg_neg, neg_mul, neg_div, eval_sub, eval_mul, eval_X, eval_C,
        neg_mul, sub_neg_eq_add] at he
      rw [gaussian_jet_step, ih (n+1) (by omega) (by omega), ih n (by omega) (by omega), he]
      ring

theorem heat_power_generating_jet (N : ℕ) (h : ℝ) (a : ℂ) (j : ℕ) (hj : j ≤ N) :
    iteratedDeriv j (fun z : ℂ => Complex.exp (((h:ℂ)/(2*N))*z^2+a*z)) 0 =
      (heat N h (X^j)).eval a := gaussian_jet_heat N h a j hj

private theorem heat_iterate_derivative (N k : ℕ) (τ : ℂ) (P : ℂ[X]) :
    derivative^[k] (heat N τ P) = heat N τ (derivative^[k] P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, heat_derivative]

private theorem taylor_heat_power_coeff (N j k : ℕ) (τ a : ℂ) :
    (taylor a (heat N τ (X^j))).coeff k = (j.choose k : ℂ) * (heat N τ (X^(j-k))).eval a := by
  rw [taylor_coeff]
  have h := congrArg (fun T : ℂ[X] → ℂ[X] => (T (heat N τ (X^j))).eval a)
    (factorial_smul_hasseDeriv (R := ℂ) (k := k))
  change (k.factorial • hasseDeriv k (heat N τ (X^j))).eval a =
    (derivative^[k] (heat N τ (X^j))).eval a at h
  rw [heat_iterate_derivative, iterate_derivative_X_pow_eq_C_mul, heat_C_mul,
    eval_mul, eval_C, nsmul_eq_mul, eval_mul, eval_natCast, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul] at h
  apply mul_left_cancel₀ (by exact_mod_cast k.factorial_ne_zero : (k.factorial:ℂ)≠0)
  linear_combination h

private theorem momentExponential_jet (m j : ℕ) (d : ℂ) :
    iteratedDeriv j (fun v : ℂ => (binomialExponential m).eval (d*v)) 0 =
      d^j*binomialFunctional m (X^j) := by
  rw [iteratedDeriv_comp_const_mul ((binomialExponential m).differentiable.contDiff : ContDiff ℂ j (fun z : ℂ => (binomialExponential m).eval z)) d]
  simp only [mul_zero]
  rw [← eval_iterated_derivative]
  dsimp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, binomialExponential_coeff, nsmul_eq_mul]
  field_simp [show (j.factorial:ℂ) ≠ 0 by exact_mod_cast j.factorial_ne_zero]

/-- Each jet of the entire transfer symbol is an explicit angular average
of the corresponding positive-heat Hermite polynomial. -/
theorem transferSymbol_jet {N : ℕ} (m j : ℕ) (hj : j ≤ N) (h : ℝ) (d : ℂ) :
    iteratedDeriv j (transferSymbol N m h d) 0 =
      ∑ k ∈ range (j+1), (taylor (-d) (heat N h (X^j))).coeff k *
        d^k * binomialFunctional m (X^k) := by
  have he : transferSymbol N m h d = fun v =>
      (binomialExponential m).eval (d*v)*gaussianGenerating ((h:ℂ)/(2*N)) (-d) v := by
    funext v
    unfold transferSymbol gaussianGenerating
    rw [mul_comm]
    congr 2
    ring
  have hc : ContDiff ℂ j (fun w : ℂ => (binomialExponential m).eval (d*w)) :=
    (binomialExponential m).differentiable.contDiff.comp (contDiff_const.mul contDiff_id)
  rw [he, iteratedDeriv_fun_mul hc.contDiffAt (by unfold gaussianGenerating; fun_prop)]
  apply sum_congr rfl
  intro k hk
  rw [momentExponential_jet, gaussian_jet_heat N h _ _ (by omega), taylor_heat_power_coeff]
  ring

theorem heat_range_sum (N : ℕ) (τ : ℂ) (n : ℕ) (Q : ℕ → ℂ[X]) :
    heat N τ (∑ j ∈ range n, Q j) = ∑ j ∈ range n, heat N τ (Q j) := by
  simp only [heat, iterate_derivative_sum, mul_sum]
  exact sum_comm

private theorem binomialFunctional_sum (m n : ℕ) (Q : ℕ → ℂ[X]) :
    binomialFunctional m (∑ k ∈ range n, Q k) = ∑ k ∈ range n, binomialFunctional m (Q k) := by
  simp only [binomialFunctional, mul_sum, finsetSum_coeff, sum_div]

private theorem binomialFunctional_C_mul (m : ℕ) (a : ℂ) (P : ℂ[X]) :
    binomialFunctional m (C a * P) = a * binomialFunctional m P := by
  simp only [binomialFunctional, mul_left_comm ((1+X)^(2*m)) (C a), coeff_C_mul]
  ring

private theorem heat_degree_le (N : ℕ) (τ : ℂ) (Q : ℂ[X]) : (heat N τ Q).natDegree ≤ Q.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le ..).trans ((natDegree_iterate_derivative ..).trans (Nat.sub_le ..))

private theorem transferSymbol_basis {N : ℕ} (m j : ℕ) (hj : j ≤ N) (h : ℝ) (d : ℂ) :
    binomialFunctional m ((heat N h (X^j)).comp (C d*X-C d)) = iteratedDeriv j (transferSymbol N m h d) 0 := by
  let H := heat N h (X^j)
  have he : H.comp (C d*X-C d) = (taylor (-d) H).comp (C d*X) := by
    simp [taylor_apply, comp_assoc, sub_eq_add_neg]
  rw [transferSymbol_jet m j hj h d]
  change binomialFunctional m (H.comp (C d*X-C d)) = _
  rw [he]
  have hd' : (taylor (-d) H).natDegree < j+1 := by
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le ((heat_degree_le ..).trans (natDegree_X_pow_le ..))
  conv_lhs => rw [(taylor (-d) H).as_sum_range_C_mul_X_pow' hd']
  rw [Polynomial.sum_comp, binomialFunctional_sum]
  apply sum_congr rfl
  intro k _
  simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow, binomialFunctional_C_mul]
  ring

/-- Exact pairing of the scalar entire symbol and the jets of any heat
output polynomial in the original normalization. -/
theorem auxiliaryDerivative_eq_jet_sum {N : ℕ} (m : ℕ) (h : ℝ) (x d : ℂ)
    (hd : d ≠ 0) {Q : ℂ[X]} (hQ : Q.natDegree ≤ N) :
    auxiliaryDerivative m x d (heat N h Q) = ∑ j ∈ range (N+1),
      (taylor (x+d) Q).coeff j * iteratedDeriv j (transferSymbol N m h d) 0 := by
  let W := taylor (x+d) Q
  have he : (heat N h Q).comp (C d*X+C x) = (heat N h W).comp (C d*X-C d) := by
    rw [show heat N h W = taylor (x+d) (heat N h Q) from (taylor_heat ..).symm]
    simp only [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, map_add]
    congr 1
    ring
  rw [auxiliaryDerivative_eq_binomial _ _ _ hd, he]
  have hW : W.natDegree < N+1 := by simpa [W, natDegree_taylor] using Nat.lt_succ_of_le hQ
  conv_lhs => rw [W.as_sum_range_C_mul_X_pow' hW]
  rw [heat_range_sum, Polynomial.sum_comp, binomialFunctional_sum]
  apply sum_congr rfl
  intro j hj
  rw [heat_C_mul, mul_comp, C_comp, binomialFunctional_C_mul,
    transferSymbol_basis m j (by simpa [Nat.lt_succ_iff] using hj) h d]

end ZeroEvolution
