/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactMinimum
import ZeroEvolution.ContactPolar

noncomputable section
open Real Filter MeasureTheory Set Metric
open scoped Topology ENNReal
namespace ZeroEvolution

/-- A finite point value rules out an atom at the evaluation point. -/
theorem no_atom_of_finite_potential (μ : FiniteMeasure ℂ) (z : ℂ)
    (h : canonicalPotential μ z ≠ ⊥) : ∀ᵐ b ∂(μ:Measure ℂ), b ≠ z := by
  obtain ⟨C,hC⟩ := (canonicalPotential_ne_bot_iff_energy_bounded μ z).mp h
  apply measure_eq_zero_iff_ae_notMem.mp
  change (μ : Measure ℂ) {z} = 0
  by_contra hn
  have hp : 0 < (μ : Measure ℂ).real {z} := ENNReal.toReal_pos hn (measure_ne_top _ _)
  obtain ⟨n,hn'⟩ := exists_nat_gt (C/(μ : Measure ℂ).real {z})
  have hle : (n:ℝ)*(μ : Measure ℂ).real {z} ≤ dyadicEnergy μ z n := by
    unfold dyadicEnergy
    calc
      _ = ∑ _j ∈ Finset.range n, (μ : Measure ℂ).real {z} := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        exact measureReal_mono (singleton_subset_iff.mpr (mem_closedBall_self (dyadicRadius_pos j).le))
  exact ((div_lt_iff₀ hp).mp hn').not_ge (hle.trans (hC n))

/-- Where the canonical potential is finite, the logarithmic
kernel is integrable and the ordinary Bochner integral gives its value. -/
theorem finite_potential_value (μ : FiniteMeasure ℂ) (z : ℂ) (h : canonicalPotential μ z ≠ ⊥) :
    Integrable (fun b : ℂ => log ‖z-b‖ - log (max 1 ‖b‖)) (μ:Measure ℂ) ∧
      canonicalPotential μ z = (normalizedPotential μ z:EReal) := by
  let r := dyadicRadius
  let K (n : ℕ) := truncatedLogKernel (r n) z
  let f (b : ℂ) := log ‖z-b‖-log (max 1 ‖b‖)
  let A := (canonicalPotential μ z).toReal
  have hv := EReal.coe_toReal (canonicalPotential_ne_top μ z) h
  have hr (j : ℕ) : r j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hK (j : ℕ) : Integrable (K j) (μ:Measure ℂ) :=
    (integrable_const (log ((1+‖z‖)/r j))).mono'
      (((continuous_truncatedLogKernel (dyadicRadius_pos j)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (.of_forall (norm_truncatedLogKernel (dyadicRadius_pos j) (hr j) le_rfl))
  have hup (j : ℕ) (b : ℂ) : K j b ≤ K 0 b := by
    apply sub_le_sub_right
    apply log_le_log (lt_max_of_lt_left (dyadicRadius_pos _))
    exact max_le_max_right _ (by simpa [r,dyadicRadius] using hr j)
  have hlow (j : ℕ) : A ≤ ∫ b, K j b ∂(μ:Measure ℂ) := by
    apply EReal.coe_le_coe_iff.mp
    rw [show (A:EReal) = canonicalPotential μ z from hv]
    exact iInf_le (fun n : ℕ => (regularizedPotential μ ((1/2:ℝ)^n) z:EReal)) j
  have ha := no_atom_of_finite_potential μ z h
  have hlim : ∀ᵐ b ∂(μ:Measure ℂ), Tendsto (fun n => K 0 b-K n b) atTop (𝓝 (K 0 b-f b)) := by
    filter_upwards [ha] with b hb
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hb.symm)
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_nhdsWithin_iff.mp dyadicRadius_tendsto).1.eventually_lt_const hp] with n hn
    simp [f,K,r,truncatedLogKernel,max_eq_right hn.le]
  have hg (j : ℕ) : Integrable (fun b => K 0 b-K j b) (μ:Measure ℂ) := (hK 0).sub (hK j)
  have hfat := lintegral_liminf_le' (u := (atTop : Filter ℕ)) (μ := (μ:Measure ℂ))
    (fun n => (hg n).aestronglyMeasurable.aemeasurable.enorm)
  have hcon : (∫⁻ b, ‖K 0 b-f b‖ₑ ∂(μ:Measure ℂ)) ≤
      liminf (fun j => ∫⁻ b, ‖K 0 b-K j b‖ₑ ∂(μ:Measure ℂ)) atTop :=
    (lintegral_congr_ae (hlim.mono fun b hb => hb.enorm.liminf_eq.symm)).le.trans hfat
  have hbd (j : ℕ) : (∫⁻ b, ‖K 0 b-K j b‖ₑ ∂(μ:Measure ℂ)) ≤ ENNReal.ofReal ((∫ b,K 0 b ∂(μ:Measure ℂ))-A) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hg j)]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [Real.norm_of_nonneg (sub_nonneg.mpr (hup j _))]
    rw [integral_sub (hK 0) (hK j)]
    exact sub_le_sub_left (hlow j) _
  have hi : Integrable (fun b => K 0 b-f b) (μ:Measure ℂ) :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hg n).aestronglyMeasurable) hlim,
      hcon.trans_lt ((liminf_le_of_frequently_le' (Frequently.of_forall hbd)).trans_lt ENNReal.ofReal_lt_top)⟩
  have hf : Integrable f (μ:Measure ℂ) := ((hK 0).sub hi).congr (.of_forall fun b => by simp)
  exact ⟨hf,canonicalPotential_of_integrable μ z ha hf⟩

theorem continuous_potential_representative {μ : FiniteMeasure ℂ} {G : ℂ → ℝ} {c : ℝ}
    (hG : Continuous G) (he : ∀ᵐ z, normalizedPotential μ z+c = G z) (w : ℂ) :
    normalizedPotential μ w + c = G w ∧ canonicalPotential μ w = (normalizedPotential μ w:EReal) := by
  have H : canonicalPotential μ w+(c:EReal) = (G w:EReal) := by
    simpa only [min_self] using canonical_shifted_minimum_at (μ := μ) (ν := μ) (a := c) (b := c) w
      hG.continuousAt (by simpa only [min_self] using he)
  have hfin : canonicalPotential μ w ≠ ⊥ := by intro h; simp [h] at H
  have hval := (finite_potential_value μ w hfin).2
  rw [hval,← EReal.coe_add,EReal.coe_eq_coe_iff] at H
  exact ⟨H,hval⟩

end ZeroEvolution

