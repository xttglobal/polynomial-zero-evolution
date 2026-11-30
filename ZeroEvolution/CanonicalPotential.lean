/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.NormalizedPotential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology

namespace ZeroEvolution

/-- Each positive truncation regularizes all poles, including atoms of the source. -/
def regularizedPotential (μ : FiniteMeasure ℂ) (δ : ℝ) (z : ℂ) : ℝ :=
  ∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ)

theorem regularizedPotential_continuous (μ : FiniteMeasure ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ ≤ 1) : Continuous (regularizedPotential μ δ) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall (fun z => ((continuous_truncatedLogKernel hδ).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · refine ⟨log ((1 + (‖w‖ + 1))/δ), ?_⟩
    have hev : ∀ᶠ z in 𝓝 w, ‖z‖ < ‖w‖+1 :=
      (continuous_norm.tendsto w).eventually_lt_const (by linarith)
    filter_upwards [hev] with z hz using ae_of_all _ (norm_truncatedLogKernel hδ hd hz.le)
  · exact ae_of_all _ (fun b => ((continuous_truncatedLogKernel hδ).comp
      (continuous_id.prodMk (continuous_const (y := b)))).tendsto w)

theorem regularizedPotential_mono (μ : FiniteMeasure ℂ) {δ ε : ℝ} (hd : 0 < δ)
    (hde : δ ≤ ε) (he : ε ≤ 1) (z : ℂ) :
    regularizedPotential μ δ z ≤ regularizedPotential μ ε z := by
  have hi {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : Integrable (truncatedLogKernel t z) (μ : Measure ℂ) :=
    (integrable_const (log ((1+‖z‖)/t))).mono'
      (((continuous_truncatedLogKernel ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel ht ht' le_rfl))
  apply integral_mono (hi hd (hde.trans he)) (hi (hd.trans_le hde) he)
  intro b
  exact sub_le_sub_right (Real.log_le_log (lt_max_of_lt_left hd) (max_le_max_right _ hde)) _

private def radius (n : ℕ) : ℝ := (1/2 : ℝ)^n
private theorem radius_pos (n : ℕ) : 0 < radius n := pow_pos (by norm_num) _
private theorem radius_le_one (n : ℕ) : radius n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- The upper-semicontinuous potential takes the value minus infinity where the logarithmic
singularity has infinite mass integral. -/
def canonicalPotential (μ : FiniteMeasure ℂ) (z : ℂ) : EReal :=
  ⨅ n : ℕ, (regularizedPotential μ (radius n) z : EReal)

theorem canonicalPotential_upperSemicontinuous (μ : FiniteMeasure ℂ) :
    UpperSemicontinuous (canonicalPotential μ) :=
  upperSemicontinuous_iInf (fun n => (continuous_coe_real_ereal.comp
    (regularizedPotential_continuous μ (radius_pos n) (radius_le_one n))).upperSemicontinuous)

theorem canonicalPotential_ne_top (μ : FiniteMeasure ℂ) (z : ℂ) :
    canonicalPotential μ z ≠ ⊤ := by
  unfold canonicalPotential
  exact (lt_of_le_of_lt (iInf_le (fun n => (regularizedPotential μ (radius n) z : EReal)) 0)
    (EReal.coe_lt_top _)).ne

/-- At a point where the logarithmic kernel is integrable and the source has no atom,
the continuous truncations recover the potential pointwise. -/
theorem canonicalPotential_of_integrable (μ : FiniteMeasure ℂ) (z : ℂ)
    (ha : ∀ᵐ b ∂(μ : Measure ℂ), b ≠ z)
    (hi : Integrable (fun b : ℂ => log ‖z-b‖ - log (max 1 ‖b‖)) (μ : Measure ℂ)) :
    canonicalPotential μ z = (normalizedPotential μ z : EReal) := by
  let K (b : ℂ) := log ‖z-b‖ - log (max 1 ‖b‖)
  have hb : Integrable (truncatedLogKernel 1 z) (μ : Measure ℂ) :=
    (integrable_const _).mono'
      (((continuous_truncatedLogKernel zero_lt_one).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel zero_lt_one le_rfl le_rfl))
  have hr : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n => regularizedPotential μ (radius n) z) atTop
      (𝓝 (normalizedPotential μ z)) := by
    apply tendsto_integral_of_dominated_convergence (fun b => ‖K b‖ + ‖truncatedLogKernel 1 z b‖)
    · intro n
      exact ((continuous_truncatedLogKernel (radius_pos n)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact hi.norm.add hb.norm
    · intro n
      filter_upwards [ha] with b hbz
      have hp : 0 < ‖z-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbz.symm)
      have hlo : K b ≤ truncatedLogKernel (radius n) z b :=
        sub_le_sub_right (log_le_log hp (le_max_right _ _)) _
      have hhi : truncatedLogKernel (radius n) z b ≤ truncatedLogKernel 1 z b :=
        sub_le_sub_right (log_le_log (lt_max_of_lt_left (radius_pos n))
          (max_le_max_right _ (radius_le_one n))) _
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (K b), norm_nonneg (truncatedLogKernel 1 z b),
          Real.norm_eq_abs (K b)]
      · linarith [le_abs_self (truncatedLogKernel 1 z b), norm_nonneg (K b),
          Real.norm_eq_abs (truncatedLogKernel 1 z b)]
    · filter_upwards [ha] with b hbz
      have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hbz.symm)
      apply tendsto_const_nhds.congr'
      filter_upwards [hr.eventually_lt_const hp] with n hn
      simp [truncatedLogKernel, max_eq_right hn.le]
  have hanti : Antitone (fun n => (regularizedPotential μ (radius n) z : EReal)) := by
    intro i j hij
    exact EReal.coe_le_coe (regularizedPotential_mono μ (radius_pos j)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (radius_le_one i) z)
  exact tendsto_nhds_unique (tendsto_atTop_iInf hanti) ((continuous_coe_real_ereal.tendsto _).comp hlim)

/-- The extended-valued potential and the real Bochner representative agree almost everywhere
for planar area. This includes arbitrary finite input measures with unbounded support. -/
theorem canonicalPotential_ae (μ : FiniteMeasure ℂ) :
    ∀ᵐ z : ℂ, canonicalPotential μ z = (normalizedPotential μ z : EReal) := by
  let P (n : ℕ) := regularizedPotential μ (radius n)
  let U := normalizedPotential μ
  have hmP (n : ℕ) : AEStronglyMeasurable (P n) volume :=
    (regularizedPotential_continuous μ (radius_pos n) (radius_le_one n)).aestronglyMeasurable
  have hmK : Measurable (fun p : ℂ × ℂ => log ‖p.1-p.2‖ - log (max 1 ‖p.2‖)) := by fun_prop
  have hmU : AEStronglyMeasurable U volume :=
    hmK.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hr : Tendsto radius atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n => Real.pi * (radius n)^2 / 2 * (μ : Measure ℂ).real univ)
      atTop (𝓝 0) := by
    simpa using (((hr.pow 2).const_mul Real.pi).div_const 2).mul_const ((μ : Measure ℂ).real univ)
  have hnorm (n : ℕ) : eLpNorm (P n - U) 1 volume ≤
      ENNReal.ofReal (Real.pi * (radius n)^2 / 2 * (μ : Measure ℂ).real univ) := by
    obtain ⟨hi,h⟩ := truncated_potential_error (μ : Measure ℂ) (radius_pos n) (radius_le_one n) univ
    have hint : Integrable (P n - U) volume :=
      (integrable_norm_iff ((hmP n).sub hmU)).mp (by
        simpa [P, U, normalizedPotential, regularizedPotential, Real.norm_eq_abs] using hi)
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hint]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [P, U, normalizedPotential, regularizedPotential, Real.norm_eq_abs] using h)
  have ht' : Tendsto (fun n => eLpNorm (P n - U) 1 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp ht)
      (fun _ => bot_le) hnorm
  obtain ⟨k,hk,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    one_ne_zero ENNReal.one_ne_top hmP hmU ht').exists_seq_tendsto_ae
  filter_upwards [ha] with z hz
  have hanti : Antitone (fun n => (P n z : EReal)) := by
    intro i j hij
    apply EReal.coe_le_coe
    exact regularizedPotential_mono μ (radius_pos j)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (radius_le_one i) z
  exact tendsto_nhds_unique ((tendsto_atTop_iInf hanti).comp hk.tendsto_atTop)
    ((continuous_coe_real_ereal.tendsto _).comp hz)

end ZeroEvolution
