/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.NormalizedPotential
import ZeroEvolution.PathBarrier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open MeasureTheory Set Filter Real Complex
open scoped Topology
namespace ZeroEvolution

/-- Negative logarithmic loss at a vertical-coordinate separation. -/
def ordinateLoss (t : ℝ) := max 0 (-Real.log |t|)

theorem integrable_ordinateLoss : Integrable ordinateLoss := by
  have he : ordinateLoss = (Icc (-1:ℝ) 1).indicator (fun t => -Real.log t) := by
    funext t
    by_cases h : t ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem h, ordinateLoss, Real.log_abs]
      have hsmall : |t| ≤ 1 := abs_le.mpr h
      exact max_eq_right (neg_nonneg.mpr (by
        rw [← Real.log_abs]; exact Real.log_nonpos (abs_nonneg _) hsmall))
    · rw [indicator_of_notMem h, ordinateLoss]
      exact max_eq_left (neg_nonpos.mpr (Real.log_nonneg (by
        simpa [abs_le] using (le_of_not_ge (show ¬|t|≤1 from fun h' => h (abs_le.mp h'))))))
  rw [he, integrable_indicator_iff measurableSet_Icc]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    (intervalIntegral.intervalIntegrable_log'.neg)

theorem good_horizontal_ordinates (μ : FiniteMeasure ℂ) :
    ∀ᵐ t : ℝ, Integrable (fun b : ℂ => ordinateLoss (t-b.im)) (μ : Measure ℂ) ∧
      ∀ᵐ b ∂(μ : Measure ℂ), t ≠ b.im := by
  let F (p : ℝ × ℂ) := ordinateLoss (p.1-p.2.im)
  have hF : Measurable F := by dsimp [F,ordinateLoss]; fun_prop
  have hi : Integrable F ((volume : Measure ℝ).prod (μ : Measure ℂ)) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun b => integrable_ordinateLoss.comp_sub_right b.im), ?_⟩
    have he : (fun b : ℂ => ∫ t : ℝ, ‖F (t,b)‖) = fun _ => ∫ t : ℝ, ‖ordinateLoss t‖ := by
      funext b
      exact integral_sub_right_eq_self (fun t : ℝ => ‖ordinateLoss t‖) b.im
    rw [he]
    exact integrable_const _
  have hne : ∀ᵐ t : ℝ, ∀ᵐ b ∂(μ : Measure ℂ), t ≠ b.im := by
    apply (Measure.ae_ae_comm (p := fun (t : ℝ) (b : ℂ) => t ≠ b.im) ?_).mpr
    · exact ae_of_all _ fun b => (volume : Measure ℝ).ae_ne b.im
    · exact (isClosed_eq continuous_fst (continuous_im.comp continuous_snd)).measurableSet.compl
  exact hi.prod_right_ae.and hne

private def rawKernel (w b : ℂ) := Real.log ‖w-b‖ - Real.log (max 1 ‖b‖)

private theorem rawKernel_ordinate_bounds (w b : ℂ) (hb : w.im ≠ b.im) :
    -Real.log (1+‖w‖) - ordinateLoss (w.im-b.im) ≤ rawKernel w b ∧
    rawKernel w b ≤ Real.log (1+‖w‖) := by
  let d := ‖w-b‖
  let B := max 1 ‖b‖
  let s := 1+‖w‖
  have hpr : 0 < |w.im-b.im| := abs_pos.mpr (sub_ne_zero.mpr hb)
  have hpd : |w.im-b.im| ≤ d := Complex.abs_im_le_norm (w-b)
  have hB : 1 ≤ B := le_max_left ..
  have hs : 1 ≤ s := by dsimp [s]; linarith [norm_nonneg w]
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hd0 : 0 < d := hpr.trans_le hpd
  have hd : d ≤ s*B := by
    have hnorm := norm_sub_le w b
    dsimp [s,d]
    nlinarith [show ‖b‖ ≤ B from le_max_right .., mul_le_mul_of_nonneg_left hB (norm_nonneg w)]
  have hlow : B ≤ s*max 1 d := by
    have h₁ : 1 ≤ max 1 d := le_max_left ..
    have h₂ : d ≤ max 1 d := le_max_right ..
    have h₃ : ‖b‖ ≤ d+‖w‖ := by have h := norm_sub_norm_le b w; rw [norm_sub_rev b w] at h; dsimp [d]; linarith
    dsimp [B,s]
    apply max_le <;> nlinarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg w)]
  have hlo := Real.log_le_log hB0 hlow
  have hhi := Real.log_le_log hd0 hd
  rw [Real.log_mul hs0.ne' hB0.ne'] at hhi
  rw [Real.log_mul hs0.ne' (lt_max_of_lt_left zero_lt_one).ne'] at hlo
  have ilog := Real.log_le_log hpr hpd
  have iloss : -Real.log |w.im-b.im| ≤ ordinateLoss (w.im-b.im) := le_max_right ..
  change -Real.log s - _ ≤ Real.log d - Real.log B ∧ _ ≤ _
  refine ⟨?_, by change Real.log d - Real.log B ≤ Real.log s; linarith⟩
  by_cases h : 1 ≤ d
  · rw [max_eq_right h] at hlo
    linarith [show 0 ≤ ordinateLoss (w.im-b.im) from le_max_left ..]
  · rw [max_eq_left (le_of_not_ge h), Real.log_one] at hlo
    linarith

/-- On almost every horizontal line the potential grows with the full mass
coefficient along both ends. The input may have unbounded support. -/
theorem horizontal_log_slope (μ : FiniteMeasure ℂ) :
    ∀ᵐ t : ℝ, ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] (w : ι → ℂ),
      (∀ i, (w i).im = t) → Tendsto (fun i => ‖w i‖) l atTop →
      Tendsto (fun i => normalizedPotential μ (w i)/Real.log (1+‖w i‖)) l (𝓝 (μ.mass : ℝ)) := by
  filter_upwards [good_horizontal_ordinates μ] with t ht
  intro ι l _ w him htop
  let s (i : ι) := 1+‖w i‖
  have hs : Tendsto s l atTop := tendsto_atTop_mono (fun i => by dsimp [s]; linarith) htop
  have hlog : Tendsto (fun i => Real.log (s i)) l atTop := Real.tendsto_log_atTop.comp hs
  have hp (b : ℂ) (hne : t ≠ b.im) :
      Tendsto (fun i => rawKernel (w i) b/Real.log (s i)) l (𝓝 1) := by
    let C := Real.log 4 + Real.log (max 1 ‖b‖)
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds (x := C) |>.div_atTop hlog)
    rw [sub_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    · filter_upwards [htop.eventually_ge_atTop (2*(1+‖b‖)), hlog.eventually_gt_atTop 0] with i hi hl
      have h₁ : s i ≤ 4*‖w i-b‖ := by
        dsimp [s]; linarith [norm_sub_norm_le (w i) b, norm_nonneg b]
      have h₂ : 0 < ‖w i-b‖ := by dsimp [s] at h₁; linarith [norm_nonneg (w i)]
      have h₃ := Real.log_le_log (by dsimp [s]; positivity) h₁
      rw [Real.log_mul (by norm_num) h₂.ne'] at h₃
      change 1-C/Real.log (s i) ≤ rawKernel (w i) b/Real.log (s i)
      rw [← div_self hl.ne', ← sub_div, div_le_div_iff_of_pos_right hl]
      dsimp [rawKernel,C]
      linarith
    · filter_upwards [hlog.eventually_gt_atTop 0] with i hi
      apply (div_le_one hi).mpr
      exact (rawKernel_ordinate_bounds _ _ (by rwa [him])).2
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure ℂ))
    (F := fun i b => rawKernel (w i) b/Real.log (s i)) (f := fun _ => (1:ℝ))
    (fun b => 1+ordinateLoss (t-b.im))
    (.of_forall fun i => by apply Measurable.aestronglyMeasurable; unfold rawKernel; fun_prop)
    (by
      filter_upwards [hlog.eventually_ge_atTop 1] with i hi
      filter_upwards [ht.2] with b hb
      have H := rawKernel_ordinate_bounds (w i) b (by rwa [him])
      rw [him] at H
      change -Real.log (s i)-_ ≤ _ ∧ _ ≤ Real.log (s i) at H
      rw [Real.norm_eq_abs, abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
      have hlo : 0 ≤ ordinateLoss (t-b.im) := le_max_left ..
      constructor <;> nlinarith [H.1, H.2, mul_le_mul_of_nonneg_left hi hlo,
        mul_nonneg hlo (zero_lt_one.trans_le hi).le])
    ((integrable_const 1).add ht.1) (ht.2.mono hp)
  simpa only [integral_div, integral_const, smul_eq_mul, mul_one,
    FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass, s, rawKernel, normalizedPotential] using h

/-- On a good ordinate the pointwise integrals are absolutely convergent,
uniformly bounded from below once the heat quadratic is added. -/
theorem good_ordinate_heat_lower (μ : FiniteMeasure ℂ) :
    ∀ᵐ t : ℝ, ∀ w : ℂ, w.im = t → ∀ h : ℝ, 0 < h →
      ∃ C : ℝ, ∀ x : ℝ, Integrable (fun b : ℂ => Real.log ‖w+x-b‖ -
        Real.log (max 1 ‖b‖)) (μ : Measure ℂ) ∧
        C ≤ heatPhase (normalizedPotential μ) h w (w+x) := by
  filter_upwards [good_horizontal_ordinates μ] with t ht
  intro w hw h hh
  let M : ℝ := (μ : Measure ℂ).real univ
  let J := ∫ b : ℂ, ordinateLoss (t-b.im) ∂(μ : Measure ℂ)
  have hm : 0 ≤ M := measureReal_nonneg
  refine ⟨-M*‖w‖-J-h*M^2/2, fun x => ?_⟩
  let s := Real.log (1+‖w+(x:ℂ)‖)
  have hs : 0 ≤ s := Real.log_nonneg (by linarith [norm_nonneg (w+(x:ℂ))])
  have H : ∀ᵐ b ∂(μ : Measure ℂ), -s-ordinateLoss (t-b.im) ≤ rawKernel (w+x) b ∧
      rawKernel (w+x) b ≤ s := ht.2.mono fun b hb => by
        have hi : (w+(x:ℂ)).im = t := by simp [hw]
        simpa only [hi] using rawKernel_ordinate_bounds (w+x) b (by rwa [hi])
  have hint : Integrable (rawKernel (w+x)) (μ : Measure ℂ) := by
    apply ((integrable_const s).add ht.1).mono' (by apply Measurable.aestronglyMeasurable; unfold rawKernel; fun_prop)
    filter_upwards [H] with b hb
    change ‖rawKernel (w+x) b‖ ≤ s+ordinateLoss (t-b.im)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hb.1,hb.2,show 0 ≤ ordinateLoss (t-b.im) from le_max_left ..]
  refine ⟨hint, ?_⟩
  have hI := integral_mono_ae ((integrable_const (-s)).sub ht.1) hint (H.mono fun b hb => hb.1)
  change (∫ b : ℂ, -s-ordinateLoss (t-b.im) ∂(μ:Measure ℂ)) ≤ _ at hI
  rw [integral_sub (integrable_const (-s)) ht.1, integral_const, smul_eq_mul] at hI
  change M*(-s)-J ≤ normalizedPotential μ (w+x) at hI
  have hs' : s ≤ ‖w‖+|x| := by
    have he := Real.log_le_sub_one_of_pos (show 0 < 1+‖w+(x:ℂ)‖ by positivity)
    have hn := norm_add_le w (x:ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at hn
    dsimp [s]; linarith
  have hq : -(h*M^2)/2 ≤ x^2/(2*h)-M*|x| := by
    have he : 0 ≤ (|x|-h*M)^2 := sq_nonneg _
    have hdiv : x^2/(2*h)*(2*h) = x^2 := div_mul_cancel₀ _ (by positivity)
    nlinarith [sq_abs x]
  simp only [heatPhase, add_sub_cancel_left, ← Complex.ofReal_pow, Complex.ofReal_re]
  nlinarith [mul_le_mul_of_nonneg_left hs' hm]

/-- Every joining contour crosses a good ordinate, giving a finite common
lower bound for the full path infimum. -/
theorem good_ordinate_barrier_lower (μ : FiniteMeasure ℂ) :
    ∀ᵐ t : ℝ, ∀ w : ℂ, w.im = t → ∀ h : ℝ, 0 < h → ∃ C : ℝ,
      (C:EReal) ≤ contourBarrier (fun z => (heatPhase (normalizedPotential μ) h w z : EReal)) := by
  filter_upwards [good_ordinate_heat_lower μ] with t ht
  intro w hw h hh
  obtain ⟨C,hC⟩ := ht w hw h hh
  refine ⟨C, le_iInf (fun γ => ?_)⟩
  obtain ⟨y,x,hy⟩ := γ.crosses_horizontal w
  apply le_trans _ (le_iSup (fun y => (heatPhase (normalizedPotential μ) h w (γ.path y):EReal)) y)
  rw [hy]
  exact EReal.coe_le_coe_iff.mpr (hC x).2

end ZeroEvolution
