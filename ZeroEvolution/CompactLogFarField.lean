/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HallHoInput
import ZeroEvolution.FinitePotentialValue

noncomputable section
open Set Filter Metric MeasureTheory Real
open scoped Topology
namespace ZeroEvolution

def ordinaryLogPotential (μ : FiniteMeasure ℂ) (w : ℂ) := ∫ b, log ‖w-b‖ ∂(μ:Measure ℂ)

theorem compact_log_offset_integrable (μ : FiniteMeasure ℂ) {R : ℝ}
    (hs : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) :
    Integrable (fun b : ℂ => log (max 1 ‖b‖)) (μ:Measure ℂ) := by
  have hc : Continuous (fun b : ℂ => log (max 1 ‖b‖)) :=
    (continuous_const.max continuous_norm).log (fun _ => (lt_max_of_lt_left zero_lt_one).ne')
  have hS : ∀ᵐ b ∂(μ:Measure ℂ), b ∈ closedBall (0:ℂ) R := by simpa [mem_closedBall] using hs
  simpa only [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hS] using
    hc.continuousOn.integrableOn_compact (μ := (μ:Measure ℂ)) (isCompact_closedBall 0 R)

theorem ordinaryLogPotential_of_finite (μ : FiniteMeasure ℂ) {R : ℝ}
    (hs : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) {w : ℂ} (hw : canonicalPotential μ w ≠ ⊥) :
    ordinaryLogPotential μ w = normalizedPotential μ w + ∫ b, log (max 1 ‖b‖) ∂(μ:Measure ℂ) := by
  rw [normalizedPotential,← integral_add (finite_potential_value μ w hw).1 (compact_log_offset_integrable μ hs)]
  simp only [sub_add_cancel]
  rfl

/-- The ordinary logarithmic potential of a compactly supported probability
has constant zero at infinity. This estimate is uniform in the direction. -/
theorem compact_log_far_field (μ : FiniteMeasure ℂ) (hm : μ.mass = 1) {R : ℝ}
    (hs : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto (fun n => ‖z n‖) l atTop) :
    Tendsto (fun n => ordinaryLogPotential μ (z n)-log ‖z n‖) l (𝓝 0) := by
  have hmass : (μ : Measure ℂ).real univ = 1 := by change (μ.mass:ℝ) = 1; exact_mod_cast hm
  have hS : ∀ᵐ b ∂(μ:Measure ℂ), b ∈ closedBall (0:ℂ) R := by simpa [mem_closedBall] using hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hlog⟩ := Metric.continuousAt_iff.mp (Real.continuousAt_log one_ne_zero) (ε/2) (half_pos hε)
  have ht := ((tendsto_const_nhds (x := R)).div_atTop hz).eventually_lt_const hδ
  filter_upwards [ht,hz.eventually_gt_atTop (max R 0)] with n hn hn'
  let w := z n
  have hw : 0 < ‖w‖ := (le_max_right _ _).trans_lt hn'
  have hb : R < ‖w‖ := (le_max_left _ _).trans_lt hn'
  have hne (x : ℂ) (hx : ‖x‖ ≤ R) : w-x ≠ 0 := by intro h; exact hb.not_ge (sub_eq_zero.mp h ▸ hx)
  have hi : Integrable (fun x : ℂ => log ‖w-x‖) (μ:Measure ℂ) := by
    have hc : ContinuousOn (fun x : ℂ => log ‖w-x‖) (closedBall 0 R) :=
      (continuous_const.sub continuous_id).norm.continuousOn.log fun x hx => norm_ne_zero_iff.mpr
        (hne x (by simpa [mem_closedBall] using hx))
    simpa only [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hS] using
      hc.integrableOn_compact (μ := (μ:Measure ℂ)) (isCompact_closedBall 0 R)
  have he : ordinaryLogPotential μ w-log ‖w‖ =
      ∫ b, log ‖w-b‖-log ‖w‖ ∂(μ:Measure ℂ) := by
    rw [integral_sub hi (integrable_const _),integral_const,hmass,one_smul]; rfl
  have heps : ∀ᵐ b ∂(μ:Measure ℂ), ‖log ‖w-b‖-log ‖w‖‖ ≤ ε/2 := by
    filter_upwards [hs] with b hbr
    have hrev : |‖w-b‖-‖w‖| ≤ R := (abs_norm_sub_norm_le (w-b) w).trans (by simpa using hbr)
    have hrat : dist (‖w-b‖/‖w‖) 1 < δ := by
      rw [Real.dist_eq,div_sub_one hw.ne',abs_div,abs_of_pos hw]
      exact (div_le_div_of_nonneg_right hrev hw.le).trans_lt hn
    simpa [Real.dist_eq,Real.log_div (norm_ne_zero_iff.mpr (hne b hbr)) hw.ne',Real.norm_eq_abs] using (hlog hrat).le
  rw [dist_zero_right,he]
  exact (norm_integral_le_of_norm_le_const heps).trans_lt (by rw [hmass,mul_one]; exact half_lt_self hε)

theorem compact_cauchy_far_field (μ : FiniteMeasure ℂ) {R : ℝ}
    (hs : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto (fun n => ‖z n‖) l atTop) :
    Tendsto (fun n => inputCauchyTransform μ (z n)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hdiff : Tendsto (fun n => ‖z n‖-R) l atTop := by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right l (-R) hz
  have hv := tendsto_inv_atTop_zero.comp hdiff
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (by simpa using hv.mul_const ((μ:Measure ℂ).real univ))
  filter_upwards [hz.eventually_gt_atTop R] with n hn
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hs] with b hbr
  rw [norm_inv]
  exact inv_anti₀ (sub_pos.mpr hn) (by linarith [norm_sub_norm_le (z n) b])

/-- Comparison at infinity fixes the additive scalar in the Hall–Ho
formula for the ordinary output potential. -/
theorem characteristic_ordinary_normalization (μ η : FiniteMeasure ℂ) (hμ : μ.mass = 1) (hη : η.mass = 1)
    {R S : ℝ} (hs : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) (hs' : ∀ᵐ b ∂(η:Measure ℂ), ‖b‖ ≤ S)
    (τ : ℂ) {a : ℝ}
    (he : ∀ p : ℂ, ordinaryLogPotential η (characteristic (inputCauchyTransform μ) τ p) + a =
      ordinaryLogPotential μ p - (τ*(inputCauchyTransform μ p)^2).re/2) : a = 0 := by
  let p (n : ℕ) := (n:ℂ)
  let w (n : ℕ) := characteristic (inputCauchyTransform μ) τ (p n)
  have hp : Tendsto (fun n => ‖p n‖) atTop atTop := by simpa [p] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm := compact_cauchy_far_field μ hs hp
  have hd : Tendsto (fun n => w n-p n) atTop (𝓝 0) := by simpa [w,characteristic] using (hm.const_mul τ).neg
  have hdist : Tendsto (fun n => ‖w n‖-‖p n‖) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => abs_norm_sub_norm_le _ _) (by simpa using hd.norm)
  have hw : Tendsto (fun n => ‖w n‖) atTop atTop := by simpa only [sub_add_cancel] using hdist.add_atTop hp
  have hratio : Tendsto (fun n => ‖w n‖/‖p n‖) atTop (𝓝 1) := by
    apply (by simpa using (hdist.div_atTop hp).add_const 1 :
      Tendsto (fun n => (‖w n‖-‖p n‖)/‖p n‖+1) atTop (𝓝 1)).congr'
    filter_upwards [hp.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne'] <;> abel
  have hlogs : Tendsto (fun n => log ‖w n‖-log ‖p n‖) atTop (𝓝 0) := by
    apply (by simpa [Function.comp_def] using Real.continuousAt_log one_ne_zero |>.tendsto.comp hratio :
      Tendsto (fun n => log (‖w n‖/‖p n‖)) atTop (𝓝 0)).congr'
    filter_upwards [hw.eventually_gt_atTop 0,hp.eventually_gt_atTop 0] with n hw' hp'
    exact Real.log_div hw'.ne' hp'.ne'
  have hc : Tendsto (fun n => (τ*(inputCauchyTransform μ (p n))^2).re/2) atTop (𝓝 0) := by
    simpa using ((Complex.continuous_re.tendsto _).comp ((hm.pow 2).const_mul τ)).div_const 2
  have H := ((compact_log_far_field μ hμ hs hp).sub hc).sub ((compact_log_far_field η hη hs' hw).add hlogs)
  simp only [sub_zero,add_zero] at H
  apply tendsto_nhds_unique (tendsto_const_nhds (x := a) (f := atTop (α := ℕ)))
  apply H.congr
  intro n
  have h := he (p n)
  change ordinaryLogPotential η (w n)+a = _ at h
  linarith

end ZeroEvolution

