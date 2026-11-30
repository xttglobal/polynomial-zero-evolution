/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferGaussian
import ZeroEvolution.HeatTransferDeformation
import ZeroEvolution.HeatTransferTails
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Complex Polynomial Finset Set MeasureTheory Filter Real ProbabilityTheory
open scoped Topology
namespace ZeroEvolution

private theorem gaussian_slice (P : ℂ[X]) (w : ℂ) (k y : ℝ) :
    polynomialHeatIntegrand P w k (w+y*I) = P.eval (w+y*I) * (Real.exp (-k*y^2):ℝ) := by
  unfold polynomialHeatIntegrand
  rw [add_sub_cancel_left,mul_pow,Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 2
  ring

private theorem integrable_gaussian_slice (P : ℂ[X]) (w : ℂ) {k : ℝ} (hk : 0 < k) :
    Integrable (fun y : ℝ => polynomialHeatIntegrand P w k (w+y*I)) := by
  let Q := taylor w P
  have he (y : ℝ) : P.eval (w+y*I) = ∑ j ∈ range (Q.natDegree+1), Q.coeff j*((y:ℂ)*I)^j := by
    rw [← eval_eq_sum_range' (Nat.lt_succ_self Q.natDegree),taylor_eval,add_comm]
  simp_rw [gaussian_slice,he,Finset.sum_mul]
  apply integrable_finsetSum
  intro j _
  have H := (integrable_rpow_mul_exp_neg_mul_sq hk (s := (j:ℝ)) (by linarith [show 0 ≤ (j:ℝ) by positivity])).ofReal (𝕜 := ℂ)
  apply (H.const_mul (Q.coeff j*I^j)).congr
  apply Filter.Eventually.of_forall
  intro y
  change (Q.coeff j*I^j)*((y^(j:ℝ)*Real.exp (-k*y^2):ℝ):ℂ) = _
  simp only [Real.rpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow,mul_pow]
  ring

/-- The ordinary line integral of the heat integrand on its vertical axis,
with the exact Gaussian normalization. -/
theorem heat_vertical_integral {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) (P : ℂ[X])
    (hp : P.natDegree ≤ n) (w : ℂ) :
    (heat n (-h) P).eval w = ((Real.sqrt (2*Real.pi*(h/n)))⁻¹:ℝ) *
      ∫ y : ℝ, polynomialHeatIntegrand P w (n/(2*h)) (w+y*I) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv := div_pos hh hn'
  rw [heat_vertical_gaussian hh.le P hp w,integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr hv).ne',
    ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun y => by
    dsimp only
    rw [gaussian_slice,Complex.real_smul,gaussianPDFReal,Real.coe_toNNReal _ hv.le,sub_zero,
      Complex.ofReal_mul,mul_comm I (y:ℂ)]
    rw [show -(y^2)/(2*(h/n))= -(n/(2*h))*y^2 by field_simp <;> ring]
    ring

/-- Cauchy deformation for any heat contour, as convergence of its
finite line integrals. The result permits different translations of the
positive and negative tails. -/
theorem heat_contour_gaussian {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) (P : ℂ[X])
    (hp : P.natDegree ≤ n) (w : ℂ) (γ : HeatContour) :
    Tendsto (fun s : ℝ => ((Real.sqrt (2*Real.pi*(h/n)))⁻¹:ℝ) *
      (∫ y in -s..s, polynomialHeatIntegrand P w (n/(2*h)) (γ.path y)*deriv γ.path y)/I)
      atTop (𝓝 ((heat n (-h) P).eval w)) := by
  let k : ℝ := n/(2*h)
  have hk : 0 < k := by dsimp [k]; positivity
  let f := polynomialHeatIntegrand P w k
  have hf : Differentiable ℂ f := by unfold f polynomialHeatIntegrand; fun_prop
  obtain ⟨F,hF⟩ := hf.isExactOn_univ
  have hF' (z : ℂ) := hF z (mem_univ _)
  obtain ⟨p,hp₀⟩ := γ.upper_tail
  obtain ⟨q,hq₀⟩ := γ.lower_tail
  have hnat : Tendsto (fun x : ℝ => x) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop];exact le_sup_right
  have hneg : Tendsto (fun x : ℝ => -x) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop];exact tendsto_neg_atTop_atBot.mono_right le_sup_left
  have upp := (heatPrimitive_tail_translation (c := p) hk hF').comp hnat
  have low := (heatPrimitive_tail_translation (c := q) hk hF').comp hneg
  have vert := intervalIntegral_tendsto_integral (integrable_gaussian_slice P w hk) tendsto_neg_atTop_atBot tendsto_id
  have combined := (vert.mul_const I).add (upp.sub low)
  simp only [sub_self,add_zero] at combined
  have result := combined.const_mul (((Real.sqrt (2*Real.pi*(h/n)))⁻¹:ℝ):ℂ) |>.div_const I
  rw [← mul_assoc,mul_div_cancel_right₀ _ Complex.I_ne_zero] at result
  rw [heat_vertical_integral hn hh P hp w]
  apply result.congr'
  filter_upwards [hp₀,tendsto_neg_atTop_atBot.eventually hq₀,eventually_ge_atTop (0:ℝ)] with s hs₀ hs₁ hs₂
  have hab : -s ≤ s := by linarith
  have hγ := (γ.integrate_primitive hf.continuous hF' hab).2
  have hν := ((verticalContour w).integrate_primitive hf.continuous hF' hab).2
  have hder (y : ℝ) : deriv (verticalContour w).path y = I := by
    simpa [verticalContour] using ((Complex.ofRealCLM.hasDerivAt.mul_const I).const_add w).deriv
  simp_rw [hder,intervalIntegral.integral_mul_const] at hν
  rw [hγ,hs₀,hs₁]
  dsimp only [verticalContour] at hν
  dsimp only [Function.comp_apply,id_eq]
  congr 2
  dsimp only [f] at hν
  rw [hν]
  ring

end ZeroEvolution
