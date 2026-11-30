/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HermiteTransformLimit
import ZeroEvolution.StieltjesInversion
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

noncomputable section
open Filter MeasureTheory Complex Metric Real Set
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

/-- Real centered semicircle density with variance d. The real square root
vanishes outside the support. -/
def semicircleDensity (d x : ℝ) := Real.sqrt (4*d - x^2)/(2*Real.pi*d)

theorem semicircleDensity_integrable {d : ℝ} (hd : 0 < d) : Integrable (semicircleDensity d) := by
  have hc : Continuous (semicircleDensity d) := by unfold semicircleDensity; fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro' (isCompact_closedBall (0:ℝ) (2*Real.sqrt d)) isClosed_closedBall
  intro x hx
  have hx' : 2*Real.sqrt d < |x| := by simpa [mem_closedBall, Real.dist_eq] using hx
  have he : 4*d-x^2 ≤ 0 := by
    nlinarith [sq_lt_sq' (by nlinarith [Real.sqrt_nonneg d, abs_nonneg x] :
      -|x| < 2*Real.sqrt d) hx', Real.sq_sqrt hd.le, sq_abs x]
  simp [semicircleDensity, Real.sqrt_eq_zero_of_nonpos he]

def semicircle (d : ℝ) (hd : 0 < d) : FiniteMeasure ℝ :=
  ⟨volume.withDensity (fun x => ENNReal.ofReal (semicircleDensity d x)),
    isFiniteMeasure_withDensity_ofReal (semicircleDensity_integrable hd).2⟩

def semicirclePotential (d : ℝ) (hd : 0 < d) (w : ℂ) : ℝ :=
  ∫ x : ℝ, Real.log ‖w-(x:ℂ)‖ ∂(semicircle d hd : Measure ℝ)

/-- The log height per initial degree of a heat-evolved monomial mode. -/
def heatMode (h s : ℝ) (w : ℂ) :=
  if hd : 0 < h*s then s*semicirclePotential (h*s) hd w else 0

theorem semicircle_support {d : ℝ} (hd : 0 < d) :
    ∀ᵐ x ∂(semicircle d hd : Measure ℝ), |x| ≤ 2*Real.sqrt d := by
  change ∀ᵐ x ∂volume.withDensity (fun t => ENNReal.ofReal (semicircleDensity d t)), _
  rw [ae_withDensity_iff (by unfold semicircleDensity; fun_prop)]
  apply ae_of_all
  intro x hx
  by_contra! e
  have h : 4*d-x^2 ≤ 0 := by
    nlinarith [sq_lt_sq' (by nlinarith [Real.sqrt_nonneg d, abs_nonneg x] :
      -|x| < 2*Real.sqrt d) e, Real.sq_sqrt hd.le, sq_abs x]
  simp [semicircleDensity, Real.sqrt_eq_zero_of_nonpos h] at hx

private theorem branch_bounded {d : ℝ} (hd : 0 < d) {z m : ℂ} (hz : 0 < z.im)
    (hm : StieltjesBranch d z m) : ‖m‖ ≤ (Real.sqrt d)⁻¹ := by
  have hm₀ : m ≠ 0 := by rintro rfl; simpa using hm.1
  have hme : z = (d:ℂ)*m+m⁻¹ := by
    apply (mul_right_cancel₀ hm₀)
    rw [add_mul, inv_mul_cancel₀ hm₀]
    linear_combination -hm.1
  have he := congrArg Complex.im hme
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.inv_im] at he
  have hi : m.im ≤ 0 := nonpos_of_mul_nonpos_right hm.2 hz
  have hi' : m.im < 0 := lt_of_le_of_ne hi (fun e => by simp [e] at he; linarith)
  have hn := Complex.normSq_pos.mpr hm₀
  have hcross := (div_eq_iff hn.ne').mp (show -m.im/m.normSq = z.im - d*m.im by linarith)
  have hbound : d*m.normSq < 1 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonpos_right h hi, mul_pos hz hn]
  rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hd)]
  have hs : (‖m‖ * Real.sqrt d)^2 < 1 := by
    rw [mul_pow, Real.sq_sqrt hd.le, Complex.sq_norm, mul_comm]
    exact hbound
  nlinarith [sq_nonneg (‖m‖*Real.sqrt d-1)]

private theorem branch_boundary {d x : ℝ} (hd : 0 < d) {m : ℂ}
    (hq : (d:ℂ)*m^2-(x:ℂ)*m+1 = 0) (hi : m.im ≤ 0) :
    -m.im / Real.pi = semicircleDensity d x := by
  have he : (2*(d:ℂ)*m-x)^2 = ((x^2-4*d:ℝ):ℂ) := by
    push_cast
    linear_combination 4*(d:ℂ)*hq
  let a := 2*d*m.re-x
  let b := 2*d*m.im
  have hre : a^2-b^2 = x^2-4*d := by
    have e := congrArg Complex.re he
    simpa [a,b,Complex.mul_re,Complex.mul_im,sq] using e
  have him : 2*a*b = 0 := by
    have e := congrArg Complex.im he
    change 2*a*b = 0
    have ee : a*b+b*a=0 := by simpa [a,b,Complex.mul_re,Complex.mul_im,sq] using e
    linear_combination ee
  have ble : b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hi
  have e : Real.sqrt (4*d-x^2) = -b := by
    by_cases t : b = 0
    · rw [t, neg_zero, Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg a])]
    · have t' : a = 0 := by rcases mul_eq_zero.mp him with h|h <;> simp_all
      apply (Real.sqrt_eq_iff_eq_sq (by nlinarith [sq_nonneg b]) (neg_nonneg.mpr ble)).mpr
      nlinarith
  rw [semicircleDensity, e]
  unfold b
  field_simp

/-- Weak boundary values of the semicircle quadratic at every real x, including
both band edges. -/
theorem stieltjesBranch_boundary_limit {d : ℝ} (hd : 0 < d) (x : ℝ) {y : ℕ → ℝ} (hy : ∀ n, 0 < y n)
    (hl : Tendsto y atTop (𝓝 0)) (m : ℕ → ℂ)
    (hm : ∀ n, StieltjesBranch d ((x:ℂ)+(y n:ℂ)*I) (m n)) :
    Tendsto (fun n => -(m n).im/Real.pi) atTop (𝓝 (semicircleDensity d x)) := by
  have hz (n : ℕ) : 0 < ((x:ℂ)+(y n:ℂ)*I).im := by simpa using hy n
  have hb (n : ℕ) : m n ∈ closedBall (0:ℂ) (Real.sqrt d)⁻¹ := by
    simpa [mem_closedBall] using branch_bounded hd (hz n) (hm n)
  have ht : Tendsto (fun n => (x:ℂ)+(y n:ℂ)*I) atTop (𝓝 (x:ℂ)) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hl).mul_const I).const_add (x:ℂ)
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨v,_,ψ,hψ,hv⟩ := (isCompact_closedBall ..).tendsto_subseq (fun n => hb (φ n))
  have hν := hφ.comp hψ.tendsto_atTop
  have hq := (((hv.pow 2).const_mul (d:ℂ)).sub ((ht.comp hν).mul hv)).add_const 1
  have e := tendsto_nhds_unique_of_eventuallyEq hq tendsto_const_nhds
    (.of_forall fun n => (hm (φ (ψ n))).1)
  have hvi : v.im ≤ 0 := le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hv)
    (.of_forall fun n => nonpos_of_mul_nonpos_right (hm _).2 (hz _))
  rw [← branch_boundary hd e hvi]
  exact ⟨ψ, ((Complex.continuous_im.continuousAt.tendsto.comp hv).neg).div_const Real.pi⟩

theorem semicircle_of_transform {μ : FiniteMeasure ℝ} {d : ℝ} (hd : 0 < d)
    (hμ : ∀ z : ℂ, 0 < z.im → StieltjesBranch d z (realStieltjes μ z)) :
    μ = semicircle d hd := by
  apply Subtype.ext
  change (μ : Measure ℝ) = (semicircle d hd : Measure ℝ)
  letI : IsFiniteMeasure (semicircle d hd : Measure ℝ) := (semicircle d hd).property
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let y := regularizationScale
  let z (n : ℕ) (x : ℝ) := (x:ℂ)+(y n:ℝ)*I
  have hz n x : 0 < (z n x).im := by simpa [z,y] using regularizationScale_pos n
  have h₁ := stieltjes_inversion μ f.toBoundedContinuousFunction regularizationScale_pos regularizationScale_limit
  have hm : Measurable (realStieltjes μ) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (f := fun p : ℂ × ℝ => (p.1-(p.2:ℂ))⁻¹)
    apply Measurable.stronglyMeasurable
    fun_prop
  have h₂ : Tendsto (fun n => ∫ x, f x * (-(realStieltjes μ (z n x)).im / Real.pi)) atTop
      (𝓝 (∫ x, f x * semicircleDensity d x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖*((Real.sqrt d)⁻¹/Real.pi))
    · intro n
      apply Measurable.aestronglyMeasurable
      have hf := f.continuous.measurable
      dsimp [z]
      fun_prop
    · exact (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.mul_const _
    · intro n
      apply ae_of_all
      intro x
      rw [norm_mul, Real.norm_eq_abs (-_ / _), abs_div, abs_neg, abs_of_pos Real.pi_pos]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans (branch_bounded hd (hz n x)
        (hμ _ (hz n x)))) Real.pi_pos.le
    · exact .of_forall fun x => (stieltjesBranch_boundary_limit hd x
        (fun n => (regularizationScale_pos n : 0 < (y n:ℝ))) regularizationScale_limit
        _ (fun n => hμ _ (hz n x))).const_mul (f x)
  have e := tendsto_nhds_unique h₁ h₂
  change _ = ∫ x, f x ∂volume.withDensity _
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold semicircleDensity; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine e.trans ?_
  apply integral_congr_ae
  exact .of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (show 0 ≤ semicircleDensity d x by unfold semicircleDensity; positivity),
      smul_eq_mul, mul_comm]

end ZeroEvolution
