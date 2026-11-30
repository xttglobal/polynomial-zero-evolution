/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CompactLogFarField
import ZeroEvolution.HallHoPDE
import ZeroEvolution.HeatScaling

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace ZeroEvolution

/-- Rotation transports the Cauchy covector by the inverse unit complex
number. Totalized kernels also satisfy the identity at individual atoms. -/
theorem inputCauchyTransform_scale (μ : FiniteMeasure ℂ) {c : ℂ} (hc : c ≠ 0) (p : ℂ) :
    inputCauchyTransform (μ.map (c*·)) (c*p) = c⁻¹*inputCauchyTransform μ p := by
  let e := Homeomorph.mulLeft₀ c hc
  unfold inputCauchyTransform
  rw [FiniteMeasure.toMeasure_map]
  change (∫ b, _ ∂Measure.map e (μ:Measure ℂ)) = _
  rw [e.measurableEmbedding.integral_map]
  change (∫ x, (c*p-c*x)⁻¹ ∂(μ:Measure ℂ)) = _
  simp_rw [← mul_sub,mul_inv_rev,mul_comm _ c⁻¹]
  rw [integral_const_mul]

theorem inputCauchyTransform_rotate_lipschitz {μ : FiniteMeasure ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L (inputCauchyTransform μ)) {c : ℂ} (hc : ‖c‖ = 1) :
    LipschitzWith L (inputCauchyTransform (μ.map (c*·))) := by
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨p,rfl⟩ := (Homeomorph.mulLeft₀ c hn).surjective x
  obtain ⟨q,rfl⟩ := (Homeomorph.mulLeft₀ c hn).surjective y
  change dist (inputCauchyTransform _ (c*p)) (inputCauchyTransform _ (c*q)) ≤ L*dist (c*p) (c*q)
  simp only [inputCauchyTransform_scale μ hn,dist_eq_norm,← mul_sub,norm_mul,norm_inv,hc,inv_one,one_mul]
  simpa only [dist_eq_norm] using hm.dist_le_mul p q

theorem ordinaryLogPotential_rotate (μ : FiniteMeasure ℂ) {c : ℂ} (hc : ‖c‖ = 1) (p : ℂ) :
    ordinaryLogPotential (μ.map (c*·)) (c*p) = ordinaryLogPotential μ p := by
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  let e := Homeomorph.mulLeft₀ c hn
  unfold ordinaryLogPotential
  rw [FiniteMeasure.toMeasure_map]
  change (∫ b, _ ∂Measure.map e (μ:Measure ℂ)) = _
  rw [e.measurableEmbedding.integral_map]
  change (∫ x, Real.log ‖c*p-c*x‖ ∂(μ:Measure ℂ)) = _
  simp only [← mul_sub,norm_mul,hc,one_mul]

theorem rotate_in_disk {μ : FiniteMeasure ℂ} {c : ℂ} (hc : ‖c‖ = 1) {R : ℝ}
    (hR : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) : ∀ᵐ b ∂((μ.map (c*·)):Measure ℂ), ‖b‖ ≤ R := by
  rw [FiniteMeasure.toMeasure_map]
  apply (ae_map_iff (by fun_prop) (measurableSet_le measurable_norm measurable_const)).mpr
  simpa only [norm_mul,hc,one_mul] using hR

/-- Simultaneous rotation of the input and heat time transports the
ordinary characteristic identity without any change of its constant. -/
theorem characteristic_identity_rotate (μ ν : FiniteMeasure ℂ) {c τ : ℂ} (hc : ‖c‖ = 1)
    (h : ∀ p, ordinaryLogPotential ν (characteristic (inputCauchyTransform μ) τ p) =
      ordinaryLogPotential μ p - (τ*(inputCauchyTransform μ p)^2).re/2) (w : ℂ) :
    let μ' := μ.map (c*·)
    ordinaryLogPotential (ν.map (c*·)) (characteristic (inputCauchyTransform μ') (c^2*τ) w) =
      ordinaryLogPotential μ' w - ((c^2*τ)*(inputCauchyTransform μ' w)^2).re/2 := by
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  obtain ⟨p,hp⟩ := (Homeomorph.mulLeft₀ c hn).surjective w
  change c*p = w at hp
  subst w
  dsimp only
  unfold characteristic
  rw [inputCauchyTransform_scale μ hn,ordinaryLogPotential_rotate μ hc]
  rw [show c*p-c^2*τ*(c⁻¹*inputCauchyTransform μ p) =
      c*characteristic (inputCauchyTransform μ) τ p by unfold characteristic; field_simp <;> ring,
    ordinaryLogPotential_rotate ν hc,h,show c^2*τ*(c⁻¹*inputCauchyTransform μ p)^2 =
      τ*(inputCauchyTransform μ p)^2 by field_simp <;> ring]

end ZeroEvolution
