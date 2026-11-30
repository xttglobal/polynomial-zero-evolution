/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferTheorem
import ZeroEvolution.HarmonicGreenDensity
import ZeroEvolution.HallHoRotation
import ZeroEvolution.HallHoDensity
import ZeroEvolution.PreparationExistence
import ZeroEvolution.CompactOutput

noncomputable section
open Set Filter Polynomial MeasureTheory Metric Real
open scoped Topology NNReal
namespace ZeroEvolution

private theorem normalized_differential (μ : FiniteMeasure ℂ) {L : ℝ≥0}
    (hm : LipschitzWith L (inputCauchyTransform μ)) (p : ℂ) :
    HasFDerivAt (normalizedPotential μ) (realDifferential (inputCauchyTransform μ p)) p :=
  normalizedPotential_hasFDerivAt_of_lipschitz_inputCauchyTransform μ hm p

/-- On the full negative short-time interval the variational phase equals
the characteristic potential, at each target. -/
theorem heatBarrier_eq_characteristic (μ : FiniteMeasure ℂ) {L : ℝ≥0} (hm : LipschitzWith L (inputCauchyTransform μ))
    {h : ℝ} (hh : 0 < h) (ht : h*L < 1) (w : ℂ) :
    heatBarrier μ w h = (characteristicPotential (normalizedPotential μ) (inputCauchyTransform μ) (-h) w:EReal) := by
  let m := inputCauchyTransform μ
  let U := normalizedPotential μ
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun z => (normalized_differential μ hm z).continuousAt
  have hv z : canonicalPotential μ z = (U z:EReal) :=
    (continuous_potential_representative (μ := μ) (c := 0) hc (by simp [U]) z).2
  have hchar : ‖(-(h:ℂ))‖*L < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] using ht
  obtain ⟨p,rfl⟩ := (characteristic_bijective hm hchar).surjective w
  rw [characteristicPotential_at hm _ hchar]
  have hw : characteristic m (-h) p = p+h*m p := by simp [characteristic]
  unfold heatBarrier
  simp_rw [hv,← EReal.coe_add]
  change contourBarrier (fun z => (heatPhase U h (characteristic m (-h) p) z:EReal)) = _
  rw [hw,characteristic_barrier hm (normalized_differential μ hm) hh ht]
  congr 1
  simp <;> ring

theorem lipschitzInput_singularToHarmonicMeasure (μ : FiniteMeasure ℂ) {L : ℝ≥0}
    (hm : LipschitzWith L (inputCauchyTransform μ)) : SingularToHarmonicMeasure (μ:Measure ℂ) :=
  absolutelyContinuous_singularToHarmonicMeasure
    (Measure.absolutelyContinuous_of_le_smul (c := (L:ENNReal)) (boundedDensity_of_lipschitz_inputCauchyTransform μ hm))

private theorem negative_short_time (H : DerivativeBarrierLowerAtNonatoms)
    (μ : FiniteMeasure ℂ) (hmass : μ.mass = 1) {L : ℝ≥0} (hm : LipschitzWith L (inputCauchyTransform μ))
    {R h : ℝ} (hR : 0 ≤ R) (hs : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) (hh : 0 < h) (ht : h*L < 1) :
    ∃ η : FiniteMeasure ℂ, η.mass = 1 ∧
      (∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n (-h) (Q n))) atTop (𝓝 η)) ∧
      ∀ p, ordinaryLogPotential η (characteristic (inputCauchyTransform μ) (-h) p) =
        ordinaryLogPotential μ p - (-(h:ℂ)*(inputCauchyTransform μ p)^2).re/2 := by
  obtain ⟨P,hP⟩ := exists_preparation μ hmass
  have hsing := lipschitzInput_singularToHarmonicMeasure μ hm
  obtain ⟨η,c,hη,hw,he⟩ := hP.heat_law_of_derivative_barrier H hsing hh
  obtain ⟨ν,_,hν⟩ := common_heat_law_of_derivative_barrier H hP hsing hh
  have hsame : ν=η := tendsto_nhds_unique (hν _ hP) hw
  subst ν
  have hs' := hP.compact_heat_output hR hs (-h) hν
  let m := inputCauchyTransform μ
  let F := characteristicPotential (normalizedPotential μ) m (-h)
  have ht' : ‖(-(h:ℂ))‖*L < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] using ht
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun z =>
    (characteristic_derivative hm (normalized_differential μ hm) (-(h:ℂ),z) ht').continuousAt.comp
      ((continuous_const.prodMk continuous_id).continuousAt)
  have he' : ∀ᵐ z, normalizedPotential η z+c = F z := by
    filter_upwards [he,canonicalPotential_ae η] with z hz hv
    rw [hv,← EReal.coe_add,heatBarrier_eq_characteristic μ hm hh ht,EReal.coe_eq_coe_iff] at hz
    exact hz
  have hv := continuous_potential_representative hcont he'
  let A (σ : FiniteMeasure ℂ) := ∫ b, log (max 1 ‖b‖) ∂(σ:Measure ℂ)
  have hin := ordinaryPotential_eq_normalized_add μ (boundedDensity_of_lipschitz_inputCauchyTransform μ hm) hs
  have hall (p : ℂ) : ordinaryLogPotential η (characteristic m (-h) p)+(c+A μ-A η) =
      ordinaryLogPotential μ p - (-(h:ℂ)*(m p)^2).re/2 := by
    let w := characteristic m (-h) p
    obtain ⟨hz,hcan⟩ := hv w
    have hfin : canonicalPotential η w ≠ ⊥ := hcan ▸ EReal.coe_ne_bot _
    have hout := ordinaryLogPotential_of_finite η hs' hfin
    change normalizedPotential η w+c = characteristicPotential _ _ _ (characteristic m (-h) p) at hz
    rw [characteristicPotential_at hm _ ht'] at hz
    change ordinaryLogPotential η w + _ = _
    change ordinaryLogPotential η w = normalizedPotential η w+A η at hout
    have hp : ordinaryLogPotential μ p = normalizedPotential μ p+A μ := hin p
    linarith
  have h0 := characteristic_ordinary_normalization μ η hmass hη hs hs' (-h) hall
  exact ⟨η,hη,hν,fun p => by simpa only [h0,add_zero] using hall p⟩

/-- The ordinary short-time potential at complex time and full weak
convergence for every preparation, downstream of the differentiation theorem. -/
theorem hallHo_short_time_of_derivative_barrier (H : DerivativeBarrierLowerAtNonatoms)
    (μ : FiniteMeasure ℂ) (hmass : μ.mass = 1) {L : ℝ≥0} (hm : LipschitzWith L (inputCauchyTransform μ))
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) {τ : ℂ} (ht : ‖τ‖*L < 1) :
    ∃ η : FiniteMeasure ℂ, η.mass = 1 ∧
      (∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n τ (Q n))) atTop (𝓝 η)) ∧
      ∀ p, ordinaryLogPotential η (characteristic (inputCauchyTransform μ) τ p) =
        ordinaryLogPotential μ p - (τ*(inputCauchyTransform μ p)^2).re/2 := by
  by_cases hτ : τ=0
  · subst τ; exact ⟨μ,hmass,fun Q hQ => by simpa using hQ.2,fun p => by simp [characteristic]⟩
  obtain ⟨c,hc,hcn,htime⟩ := time_scale_factor hτ (R := 1) zero_lt_one
  simp only [one_pow,div_one] at htime
  have hn : ‖c⁻¹‖ = 1 := by simp [hcn]
  let μ' := μ.map (c⁻¹*·)
  have hμ' : μ'.mass = 1 := (μ.map_apply (show Measurable (c⁻¹*·) by fun_prop) MeasurableSet.univ).trans hmass
  have hinv : μ'.map (c*·) = μ := by
    apply FiniteMeasure.toMeasure_injective
    simp only [μ',FiniteMeasure.toMeasure_map,Measure.map_map (by fun_prop : Measurable (c*·)) (by fun_prop : Measurable (c⁻¹*·))]
    simp [Function.comp_def,← mul_assoc,hc]
  obtain ⟨ν,hν,hw,he⟩ := negative_short_time H μ' hμ' (inputCauchyTransform_rotate_lipschitz hm hn)
    hR (rotate_in_disk hn hs) (norm_pos_iff.mpr hτ) ht
  refine ⟨ν.map (c*·),(ν.map_apply (show Measurable (c*·) by fun_prop) MeasurableSet.univ).trans hν,?_,?_⟩
  · intro Q hQ
    have hw' := heat_limit_scale hc (hw _ (hQ.scale (inv_ne_zero hc)))
    have hcancel (F : ℂ[X]) : scaleInput c (scaleInput c⁻¹ F) = F := by
      simpa only [inv_inv] using scaleInput_inv (inv_ne_zero hc) F
    simpa only [htime,hcancel] using hw'
  · intro p
    have hp := characteristic_identity_rotate μ' ν hcn he p
    simpa only [hinv,htime] using hp

end ZeroEvolution
