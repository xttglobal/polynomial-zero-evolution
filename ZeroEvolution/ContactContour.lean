/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TaylorRecovery
import ZeroEvolution.HeatTransferLoop
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Filter Set Polynomial Complex Finset
open scoped Topology
namespace ZeroEvolution

/-- A continuous logarithm of a differentiable nonvanishing curve has its
usual derivative, even when the curve crosses the principal logarithm's cut. -/
theorem contour_log_hasDerivAt {γ γ' L : ℝ → ℂ} (hL : Continuous L) (he : ∀ s, Complex.exp (L s) = γ s)
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (s : ℝ) : HasDerivAt L (γ' s/γ s) s := by
  have hn : γ s ≠ 0 := he s ▸ Complex.exp_ne_zero _
  have hsl : γ s/γ s ∈ Complex.slitPlane := by rw [div_self hn]; exact Complex.one_mem_slitPlane
  have hh := ((Complex.hasDerivAt_log hsl).scomp s ((hγ s).div_const (γ s))).add_const (L s)
  simp only [div_self hn, inv_one,smul_eq_mul,mul_one] at hh
  apply hh.congr_of_eventuallyEq
  have ht : Tendsto (fun t => ((L t-L s).im)) (𝓝 s) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_im.tendsto (L s-L s)).comp ((hL.tendsto s).sub_const (L s))
  filter_upwards [ht.eventually_const_lt (neg_lt_zero.mpr Real.pi_pos),
    ht.eventually_lt_const Real.pi_pos] with t ht₁ ht₂
  change L t = Complex.log (γ t/γ s)+L s
  rw [← he t,← he s,← Complex.exp_sub,Complex.log_exp ht₁ ht₂.le,sub_add_cancel]

private theorem laurent_loop_integral {γ γ' : ℝ → ℂ} (hγ : ∀ s, HasDerivAt γ (γ' s) s)
    (hd : Continuous γ') (hn : ∀ s, γ s ≠ 0) (hper : γ 1 = γ 0)
    (hwind : (∫ t in (0:ℝ)..1, γ' t/γ t) = (2*Real.pi:ℂ)*I) (j k : ℕ) :
    (∫ t in (0:ℝ)..1, γ' t * γ t^j / γ t^(k+1)) = if j=k then (2*Real.pi:ℂ)*I else 0 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr (fun s => (hγ s).continuousAt)
  by_cases hj : j=k
  · subst j
    rw [if_pos rfl,← hwind]
    apply intervalIntegral.integral_congr
    intro t _
    change γ' t * γ t ^ k / γ t ^ (k+1) = γ' t / γ t
    rw [pow_succ]
    field_simp [hn t]
  rw [if_neg hj]
  let m : ℤ := (j:ℤ)-k
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by dsimp [m]; omega)
  have hf (t : ℝ) : HasDerivAt (fun s => γ s^m/(m:ℂ)) (γ' t*γ t^j/γ t^(k+1)) t := by
    have h := ((hasDerivAt_zpow m (γ t) (Or.inl (hn t))).scomp t (hγ t)).div_const (m:ℂ)
    apply h.congr_deriv
    symm
    change _ = (γ' t*((m:ℂ)*γ t^(m-1)))/(m:ℂ)
    rw [show m-1 = (j:ℤ)-(k+1:ℕ) by dsimp [m]; omega, zpow_sub₀ (hn t),zpow_natCast,zpow_natCast]
    field_simp
  have hi : Continuous (fun t => γ' t*γ t^j/γ t^(k+1)) :=
    (hd.mul (hγc.pow _)).div (hγc.pow _) (fun s => pow_ne_zero _ (hn s))
  simpa [hper] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hi.intervalIntegrable 0 1)

/-- Exact coefficient Cauchy formula on a differentiable closed loop with one
positive turn about the origin. The continuous logarithm is allowed to wind. -/
theorem polynomial_coefficient_contour (P : ℂ[X]) (k : ℕ) {γ γ' L : ℝ → ℂ}
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hd : Continuous γ') (hL : Continuous L)
    (he : ∀ s, Complex.exp (L s) = γ s) (hper : γ 1 = γ 0)
    (hlift : L 1-L 0 = (2*Real.pi:ℂ)*I) :
    (∫ t in (0:ℝ)..1, P.eval (γ t)*γ' t/γ t^(k+1)) = P.coeff k*((2*Real.pi:ℂ)*I) := by
  have hn (s : ℝ) : γ s ≠ 0 := he s ▸ Complex.exp_ne_zero _
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr (fun s => (hγ s).continuousAt)
  have hw : (∫ t in (0:ℝ)..1, γ' t/γ t) = (2*Real.pi:ℂ)*I :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => contour_log_hasDerivAt hL he hγ t)
      ((hd.div hγc hn).intervalIntegrable 0 1)).trans hlift
  let n := max (P.natDegree+1) (k+1)
  have hP : P.natDegree < n := (Nat.lt_succ_self _).trans_le (le_max_left ..)
  have hk : k < n := (Nat.lt_succ_self _).trans_le (le_max_right ..)
  have hi (j : ℕ) : Continuous (fun t => P.coeff j * (γ' t*γ t^j/γ t^(k+1))) :=
    continuous_const.mul ((hd.mul (hγc.pow _)).div (hγc.pow _) (fun s => pow_ne_zero _ (hn s)))
  rw [show (fun t => P.eval (γ t)*γ' t/γ t^(k+1)) =
      fun t => ∑ j ∈ range n, P.coeff j*(γ' t*γ t^j/γ t^(k+1)) by
    funext t
    rw [eval_eq_sum_range' hP,Finset.sum_mul, Finset.sum_div]
    apply sum_congr rfl
    intro j _
    ring,intervalIntegral.integral_finsetSum (fun j _ => (hi j).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, laurent_loop_integral hγ hd hn hper hw,
    mul_ite,mul_zero]
  rw [Finset.sum_ite_eq' _ k]
  simp [hk]

/-- Cauchy's estimate for an arbitrary smooth loop in the translated
coordinate, with a prefactor independent of the degree and derivative order. -/
theorem derivative_enclosing_contour_bound (P : ℂ[X]) (w : ℂ) (k : ℕ) {γ γ' L : ℝ → ℂ}
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hd : Continuous γ') (hL : Continuous L)
    (he : ∀ s, Complex.exp (L s) = γ s) (hper : γ 1 = γ 0)
    (hlift : L 1-L 0 = (2*Real.pi:ℂ)*I) {M K : ℝ} (hM : 0 ≤ M)
    (hP : ∀ s ∈ Icc (0:ℝ) 1, ‖P.eval (γ s+w)‖ ≤ M*‖γ s‖^k)
    (hK : ∀ s ∈ Icc (0:ℝ) 1, ‖γ' s‖ ≤ K*‖γ s‖) :
    ‖(macDerivative k P).eval w‖ ≤ M*K/(2*Real.pi) := by
  have hc := polynomial_coefficient_contour (taylor w P) k hγ hd hL he hper hlift
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun t => (taylor w P).eval (γ t)*γ' t/γ t^(k+1)) (C := M*K) (by
      intro s hs
      have hx : s ∈ Icc (0:ℝ) 1 := by have h := uIoc_subset_uIcc hs; simpa using h
      have hN : 0 < ‖γ s‖ := norm_pos_iff.mpr (he s ▸ Complex.exp_ne_zero _)
      rw [norm_div,norm_mul,norm_pow,taylor_eval,div_le_iff₀ (pow_pos hN _),pow_succ]
      calc _ ≤ (M*‖γ s‖^k) * (K*‖γ s‖) :=
            mul_le_mul (hP s hx) (hK s hx) (norm_nonneg _) (mul_nonneg hM (pow_nonneg hN.le _))
           _ = _ := by ring)
  have hcoef : (macDerivative k P).eval w = (taylor w P).coeff k := by
    rw [taylor_coeff,macDerivative, ← factorial_smul_hasseDeriv]
    simp [nsmul_eq_mul,C_eq_natCast,Nat.factorial_ne_zero]
  rw [hc,norm_mul,norm_mul,norm_mul, Complex.norm_I,mul_one, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hh
  rw [hcoef,le_div_iff₀ Real.two_pi_pos]
  simpa using hh

/-- The lifted winding angle stored in an enclosing Jordan loop supplies the
continuous logarithm required by the coefficient integral. -/
theorem EnclosingLoop.exists_log_lift (γ : EnclosingLoop 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ s, Complex.exp (L s) = γ.path s) ∧ L 1-L 0 = (2*Real.pi:ℂ)*I := by
  let L (s : ℝ) : ℂ := (Real.log ‖γ.path s‖:ℝ)+(γ.angle s:ℂ)*I
  have hn (s : ℝ) : γ.path s ≠ 0 := by simpa using γ.avoids s
  have hc : Continuous L := by
    apply (Complex.continuous_ofReal.comp (γ.smooth.continuous.norm.log (fun s => norm_ne_zero_iff.mpr (hn s)))).add
      ((Complex.continuous_ofReal.comp γ.angle_cont).mul continuous_const)
  have he (s : ℝ) : Complex.exp (L s) = γ.path s := by
    dsimp [L]
    rw [Complex.exp_add_mul_I,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr (hn s))]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simpa [Complex.mul_re,Complex.add_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re] using (γ.re_eq s).symm
    · simpa [Complex.mul_re,Complex.add_im,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re] using (γ.im_eq s).symm
  refine ⟨L,hc,he,?_⟩
  have hp : γ.path 1 = γ.path 0 := by simpa using γ.periodic 0
  have ha : γ.angle 1 = γ.angle 0+2*Real.pi := by simpa using γ.wind 0
  dsimp [L]
  rw [hp,ha]
  push_cast
  ring

/-- Cauchy's polynomial estimate with the paper's enclosing smooth
Jordan loop definition in the coordinate translated to the evaluation point. -/
theorem EnclosingLoop.derivative_bound (γ : EnclosingLoop 0) (P : ℂ[X]) (w : ℂ) (k : ℕ)
    {M K : ℝ} (hM : 0 ≤ M)
    (hP : ∀ s ∈ Icc (0:ℝ) 1, ‖P.eval (γ.path s+w)‖ ≤ M*‖γ.path s‖^k)
    (hK : ∀ s ∈ Icc (0:ℝ) 1, ‖deriv γ.path s‖ ≤ K*‖γ.path s‖) :
    ‖(macDerivative k P).eval w‖ ≤ M*K/(2*Real.pi) := by
  obtain ⟨L,hL,he,hw⟩ := γ.exists_log_lift
  refine derivative_enclosing_contour_bound P w k
    (fun s => (γ.smooth.differentiable (by simp) s).hasDerivAt) (γ.smooth.continuous_deriv (by simp))
    hL he (by simpa using γ.periodic 0) hw hM hP hK

end ZeroEvolution
