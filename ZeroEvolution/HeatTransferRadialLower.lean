/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferRadial
import ZeroEvolution.HeatTransferOrdinates

noncomputable section
open MeasureTheory Set Filter Real Complex
open scoped Topology
namespace ZeroEvolution

private def annularLoss (t a : ℝ) := if a < 1/2 then 2*a else Real.log 4 + ordinateLoss (t-a)

private theorem annularLoss_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : 0 ≤ annularLoss t a := by
  unfold annularLoss
  split_ifs
  · positivity
  · exact add_nonneg (Real.log_nonneg (by norm_num)) (le_max_left ..)

private theorem annularLoss_dominates {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (1:ℝ) 2)
    (hne : t ≠ a) : Real.log (max t a)-Real.log |t-a| ≤ annularLoss t a := by
  have htpos := zero_lt_one.trans_le ht.1
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmax : 0 < max t a := lt_max_of_lt_left htpos
  unfold annularLoss
  split_ifs with h
  · have hat : a < t := by linarith [ht.1]
    rw [max_eq_left hat.le, abs_of_pos (sub_pos.mpr hat), ← Real.log_div htpos.ne' (sub_pos.mpr hat).ne']
    have h' := Real.log_le_sub_one_of_pos (div_pos htpos (sub_pos.mpr hat))
    have he : t/(t-a) ≤ 1+2*a := by
      apply (div_le_iff₀ (sub_pos.mpr hat)).mpr
      nlinarith [mul_nonneg ha (sub_nonneg.mpr ht.1),
        mul_nonneg ha (by linarith : 0 ≤ 1-2*a)]
    linarith
  · by_cases h4 : a ≤ 4
    · have h₁ := Real.log_le_log hmax (max_le (ht.2.trans (by norm_num : (2:ℝ)≤4)) h4)
      linarith [show -Real.log |t-a| ≤ ordinateLoss (t-a) from le_max_right ..]
    · have hat : t < a := by linarith [ht.2]
      rw [max_eq_right hat.le, abs_of_neg (sub_neg.mpr hat), ← Real.log_div (htpos.trans hat).ne' (neg_pos.mpr (sub_neg.mpr hat)).ne']
      apply (Real.log_le_log (div_pos (htpos.trans hat) (by linarith)) (show a/(-(t-a)) ≤ 4 from
        (div_le_iff₀ (by linarith)).mpr (by linarith [ht.2]))).trans
      linarith [show 0 ≤ ordinateLoss (t-a) from le_max_left ..]

private theorem diluted_error (μ : FiniteMeasure ℂ) (w : ℂ) :
    Tendsto (fun R : ℝ => ∫ b : ℂ, if ‖w-b‖/R < 1/2 then 2*(‖w-b‖/R)
      else Real.log 4 + (∫ u : ℝ, ordinateLoss u ∂volume) ∂(μ : Measure ℂ)) atTop (𝓝 0) := by
  let C := Real.log 4 + ∫ u : ℝ, ordinateLoss u
  have hC : 0 ≤ C := add_nonneg (Real.log_nonneg (by norm_num)) (integral_nonneg fun _ => le_max_left ..)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (μ:Measure ℂ))
    (F := fun R b => if ‖w-b‖/R < 1/2 then 2*(‖w-b‖/R) else C)
    (f := fun _ => (0:ℝ)) (fun _ => 1+C)
    (.of_forall fun R => by
      apply Measurable.aestronglyMeasurable
      apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) <;> fun_prop)
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
        apply ae_of_all
        intro b
        split_ifs with ha
        · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
          linarith
        · rw [Real.norm_eq_abs,abs_of_nonneg hC]; linarith)
    (integrable_const _) (.of_forall fun b => by
      have h₁ := (tendsto_const_nhds (x := ‖w-b‖)).div_atTop tendsto_id
      have h₂ := (tendsto_const_nhds (x := (2:ℝ))).mul h₁
      simp only [mul_zero] at h₂
      apply h₂.congr'
      filter_upwards [h₁.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with R hR
      change ‖w-b‖/R < 1/2 at hR
      exact (if_pos hR).symm)
  simpa only [integral_zero] using h

private def unitRadialInterval : Measure ℝ := volume.restrict (Icc 1 2)

private instance : IsProbabilityMeasure unitRadialInterval := ⟨by
  norm_num [unitRadialInterval, Real.volume_Icc]⟩

private theorem annularLoss_average {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun t => annularLoss t a) unitRadialInterval ∧
    (∫ t, annularLoss t a ∂unitRadialInterval) ≤
      if a < 1/2 then 2*a else Real.log 4 + ∫ u : ℝ, ordinateLoss u := by
  unfold annularLoss
  split_ifs
  · exact ⟨integrable_const _,by simp⟩
  · have hi := (integrable_ordinateLoss.comp_sub_right a)
    have hi' : Integrable (fun t => ordinateLoss (t-a)) unitRadialInterval := hi.integrableOn
    refine ⟨(integrable_const _).add hi', ?_⟩
    rw [integral_add (integrable_const (Real.log 4)) hi', integral_const, probReal_univ, one_smul]
    apply add_le_add_right
    apply (setIntegral_le_integral hi (.of_forall fun _ => le_max_left ..)).trans_eq
    exact integral_sub_right_eq_self ordinateLoss a

private theorem radius_with_small_loss (μ : FiniteMeasure ℂ) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ t ∈ Icc (1:ℝ) 2,
      (∀ᵐ b ∂(μ : Measure ℂ), t ≠ ‖w-b‖/R) ∧
      Integrable (fun b : ℂ => annularLoss t (‖w-b‖/R)) (μ : Measure ℂ) ∧
      (∫ b : ℂ, annularLoss t (‖w-b‖/R) ∂μ) < ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ), (diluted_error μ w).eventually_lt_const hε] with R hR hsmall
  let a (b : ℂ) := ‖w-b‖/R
  let E (p : ℝ × ℂ) := annularLoss p.1 (a p.2)
  let T (b : ℂ) := if a b < 1/2 then 2*a b else Real.log 4 + ∫ t : ℝ, ordinateLoss t
  have hme : Measurable E := by
    dsimp [E,annularLoss,ordinateLoss,a]
    apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) <;> fun_prop
  have hT : Integrable T (μ:Measure ℂ) := by
    let C := Real.log 4 + ∫ t : ℝ, ordinateLoss t
    apply (integrable_const (1+|C|)).mono' (by
      apply Measurable.aestronglyMeasurable
      dsimp [T,a]
      apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) <;> fun_prop)
    apply ae_of_all
    intro b
    change ‖if a b<1/2 then 2*a b else C‖ ≤ _
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [a]; positivity)]
      linarith [abs_nonneg C]
    · rw [Real.norm_eq_abs]; linarith
  have hrow (b : ℂ) := annularLoss_average (a := a b) (by dsimp [a]; positivity)
  have hE : Integrable E (unitRadialInterval.prod (μ:Measure ℂ)) := by
    apply (integrable_prod_iff' hme.aestronglyMeasurable).mpr
    refine ⟨.of_forall (fun b => (hrow b).1),?_⟩
    apply hT.mono' hme.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    apply ae_of_all
    intro b
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [E,Real.norm_eq_abs,abs_of_nonneg (annularLoss_nonneg (show 0 ≤ a b by dsimp [a]; positivity) _)]
    exact (hrow b).2
  have hI : (∫ t, ∫ b, E (t,b) ∂(μ:Measure ℂ) ∂unitRadialInterval) < ε := by
    rw [integral_integral_swap hE]
    exact (integral_mono hE.integral_prod_right hT (fun b => (hrow b).2)).trans_lt hsmall
  letI : NullSingletonClass unitRadialInterval := by unfold unitRadialInterval; infer_instance
  have hne : ∀ᵐ t ∂unitRadialInterval, ∀ᵐ b ∂(μ:Measure ℂ), t ≠ a b := by
    apply (Measure.ae_ae_comm (p := fun t b => t ≠ a b) ?_).mpr
    · exact .of_forall fun b => (unitRadialInterval.ae_ne (a b))
    · exact (isClosed_eq continuous_fst (by dsimp [a]; fun_prop)).measurableSet.compl
  have hmem : ∀ᵐ t ∂unitRadialInterval, t ∈ Icc 1 2 := ae_restrict_mem measurableSet_Icc
  by_contra! hf
  have hb : ∀ᵐ t ∂unitRadialInterval, ε ≤ ∫ b, E (t,b) ∂(μ:Measure ℂ) := by
    filter_upwards [hmem,hne,hE.prod_right_ae] with t ht hneq hint
    exact hf t ht hneq hint
  have hl := integral_mono_ae (integrable_const ε) hE.integral_prod_left hb
  exact (not_lt_of_ge (by simpa using hl)) hI

private theorem radial_lower_point (w z b : ℂ) {R t δ : ℝ} (hR : 0 < R) (ht : t ∈ Icc (1:ℝ) 2)
    (hz : ‖z-w‖ = R*t) (hne : t ≠ ‖w-b‖/R) (hd : 0 < δ) :
    meanKernel w (R*t) b - annularLoss t (‖w-b‖/R) ≤ truncatedLogKernel δ z b := by
  let a := ‖w-b‖/R
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hR.le
  have hab : R*a = ‖w-b‖ := by dsimp [a]; field_simp
  have htpos := zero_lt_one.trans_le ht.1
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlo : R*|t-a| ≤ max δ ‖z-b‖ := by
    have hh := abs_norm_sub_norm_le (z-w) (b-w)
    rw [show (z-w)-(b-w) = z-b by ring, hz, norm_sub_rev b w, ← hab, ← mul_sub,
      abs_mul, abs_of_pos hR] at hh
    exact hh.trans (le_max_right ..)
  have h₁ := Real.log_le_log (mul_pos hR hpos) hlo
  rw [Real.log_mul hR.ne' hpos.ne'] at h₁
  have he : max (R*t) ‖w-b‖ = R*max t a := by rw [← hab, mul_max_of_nonneg _ _ hR.le]
  have h₂ := annularLoss_dominates ha ht hne
  unfold meanKernel truncatedLogKernel
  rw [he, Real.log_div (mul_pos hR (lt_max_of_lt_left htpos)).ne' (lt_max_of_lt_left zero_lt_one).ne',
    Real.log_mul hR.ne' (lt_max_of_lt_left htpos).ne']
  change _ - annularLoss t a ≤ _
  linarith

/-- Beyond every prescribed threshold there is a circle on whose *entire*
circumference the canonical potential is within ε from below of its Jensen
mean. The choice allows atoms and unbounded supports. -/
theorem canonicalPotential_good_radii (μ : FiniteMeasure ℂ) (w : ℂ) {ε : ℝ} (hε : 0 < ε) (R₀ : ℝ) :
    ∃ r : ℝ, R₀ ≤ r ∧ 0 < r ∧ ∀ z : ℂ, ‖z-w‖ = r →
      ((centeredRadialMean μ w r-ε : ℝ):EReal) ≤ canonicalPotential μ z := by
  obtain ⟨R,hR,hR₀,t,ht,hne,hi,hE⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop R₀).and (radius_with_small_loss μ w hε))).exists
  have hRt : R ≤ R*t := le_mul_of_one_le_right hR.le ht.1
  refine ⟨R*t,hR₀.trans hRt,hR.trans_le hRt,fun z hz => le_iInf (fun n => ?_)⟩
  let δ := (1/2:ℝ)^n
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd₁ : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hk : Integrable (truncatedLogKernel δ z) (μ:Measure ℂ) := by
    apply (integrable_const _).mono' (((continuous_truncatedLogKernel hd).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact .of_forall (norm_truncatedLogKernel hd hd₁ (le_refl ‖z‖))
  have hm := integrable_meanKernel μ w (hR.trans_le hRt)
  have hI := integral_mono_ae (hm.sub hi) hk (hne.mono fun b hb => radial_lower_point w z b hR ht hz hb hd)
  simp only [Pi.sub_apply] at hI
  rw [integral_sub hm hi] at hI
  apply EReal.coe_le_coe_iff.mpr
  exact (sub_le_sub_left hE.le _).trans hI

end ZeroEvolution
