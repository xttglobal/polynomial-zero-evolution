/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ObstacleProbeDetection
import ZeroEvolution.FiniteLogBounds

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace ZeroEvolution

private theorem IsCompactObstacleSweep.avoids_poles {K : Set ℂ} (hK : IsCompact K)
    {input τ source : FiniteMeasure ℂ} (h : IsCompactObstacleSweep K input source τ)
    (hf : ∀ w ∈ K, canonicalPotential source w ≠ ⊥) (ρ : FiniteMeasure ℂ) :
    ∀ᵐ z ∂(τ:Measure ℂ), canonicalPotential ρ z ≠ ⊥ := by
  obtain ⟨σ,he,_,hp⟩ := h.outside
  rw [he,ae_add_measure_iff]
  constructor
  · filter_upwards [ae_restrict_mem (μ := (source:Measure ℂ)) hK.measurableSet,
      ae_restrict_of_ae (ae_infinite_self_potential_on_pole_set source ρ)] with z hz h
    exact fun eq => hf z hz (h eq)
  · exact measure_eq_zero_iff_ae_notMem.mp (hp ρ)

/-- Equal-mass sweeps onto a compact contact set coincide when the source
potentials differ by a constant there and are uniformly bounded below. -/
theorem compact_obstacle_sweeps_equal {K : Set ℂ} (hK : IsCompact K) {η₀ : FiniteMeasure ℂ}
    (hη₀ : IsObstacleProbe K η₀) {input m u α β : FiniteMeasure ℂ}
    (hm : IsCompactObstacleSweep K input m α) (hu : IsCompactObstacleSweep K input u β)
    (hmass : m.mass=u.mass) {b c s : ℝ}
    (hlm : ∀ w ∈ K, (b:EReal) ≤ canonicalPotential m w)
    (hlu : ∀ w ∈ K, (c:EReal) ≤ canonicalPotential u w)
    (hs : ∀ w ∈ K, normalizedPotential m w-normalizedPotential u w=s) : α=β := by
  have hmf (w : ℂ) (hw : w ∈ K) := ne_bot_of_gt ((EReal.bot_lt_coe b).trans_le (hlm w hw))
  have huf (w : ℂ) (hw : w ∈ K) := ne_bot_of_gt ((EReal.bot_lt_coe c).trans_le (hlu w hw))
  obtain ⟨A,hA⟩ := hm.difference_constant hK hη₀
  obtain ⟨B,hB⟩ := hu.difference_constant hK hη₀
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have haR := hm.supported.mono fun w hw => hR w hw
  have hbR := hu.supported.mono fun w hw => hR w hw
  have hη : α.mass=β.mass := hm.mass.trans (hmass.trans hu.mass.symm)
  let a := ∫ w, log (max 1 ‖w‖) ∂(α:Measure ℂ)
  let d := ∫ w, log (max 1 ‖w‖) ∂(β:Measure ℂ)
  let M := s+A-B+a-d
  have all (ρ : FiniteMeasure ℂ) (hρ : ∀ᵐ w ∂(ρ:Measure ℂ), w ∈ K)
      (hp : ∀ σ : FiniteMeasure ℂ, ∀ᵐ w ∂(ρ:Measure ℂ), canonicalPotential σ w ≠ ⊥) :
      FiniteLogInteraction (ρ:Measure ℂ) (α:Measure ℂ) ∧ FiniteLogInteraction (ρ:Measure ℂ) (β:Measure ℂ) ∧
      ∀ᵐ w ∂(ρ:Measure ℂ), ordinaryLogPotential α w-ordinaryLogPotential β w=M := by
    have h := hρ.and ((hA ρ hρ (hp ρ)).and (hB ρ hρ (hp ρ)))
    have hr := hρ.mono fun _ hw => hR _ hw
    constructor
    · apply finiteLogInteraction_of_lower_bound ρ α (b := b+A) hr haR
      filter_upwards [h,hp α] with w ⟨hw,h₁,h₂⟩ hα
      have hv := hlm w hw
      rw [(finite_potential_value m w (hmf w hw)).2,EReal.coe_le_coe_iff] at hv
      rw [(finite_potential_value α w hα).2,EReal.coe_le_coe_iff]
      linarith
    constructor
    · apply finiteLogInteraction_of_lower_bound ρ β (b := c+B) hr hbR
      filter_upwards [h,hp β] with w ⟨hw,h₁,h₂⟩ hβ
      have hv := hlu w hw
      rw [(finite_potential_value u w (huf w hw)).2,EReal.coe_le_coe_iff] at hv
      rw [(finite_potential_value β w hβ).2,EReal.coe_le_coe_iff]
      linarith
    · filter_upwards [h,hp α,hp β] with w ⟨hw,h₁,h₂⟩ hα hβ
      rw [ordinaryLogPotential_of_finite α haR hα,ordinaryLogPotential_of_finite β hbR hβ]
      dsimp only [M,a,d]
      linarith [hs w hw]
  obtain ⟨h₁,h₂,eα⟩ := all α hm.supported (hm.avoids_poles hK hmf)
  obtain ⟨h₃,h₄,eβ⟩ := all β hu.supported (hu.avoids_poles hK huf)
  have mass : (α:Measure ℂ) univ=(β:Measure ℂ) univ := by simpa only [← FiniteMeasure.ennreal_mass,hη]
  apply FiniteMeasure.toMeasure_injective
  apply eq_of_log_charge_zero _ _ mass haR hbR h₁ h₂ h₃ h₄
  have row (ρ : FiniteMeasure ℂ) (h₁ : FiniteLogInteraction (ρ:Measure ℂ) (α:Measure ℂ))
      (h₂ : FiniteLogInteraction (ρ:Measure ℂ) (β:Measure ℂ))
      (h : ∀ᵐ w ∂(ρ:Measure ℂ), ordinaryLogPotential α w-ordinaryLogPotential β w=M) :
      radialInteraction ρ α log-radialInteraction ρ β log=(ρ:Measure ℂ).real univ*M := by
    rw [radialInteraction,radialInteraction,integral_prod _ h₁.2,integral_prod _ h₂.2]
    change (∫ w, ordinaryLogPotential α w ∂(ρ:Measure ℂ))-(∫ w, ordinaryLogPotential β w ∂(ρ:Measure ℂ))=_
    rw [← integral_sub (show Integrable (ordinaryLogPotential α) (ρ:Measure ℂ) from h₁.2.integral_prod_left)
      (show Integrable (ordinaryLogPotential β) (ρ:Measure ℂ) from h₂.2.integral_prod_left),
      integral_congr_ae h,integral_const,smul_eq_mul]
  have e₁ := row α h₁ h₂ eα
  have e₂ := row β h₃ h₄ eβ
  have hr : (α:Measure ℂ).real univ=(β:Measure ℂ).real univ := congrArg ENNReal.toReal mass
  rw [hr] at e₁
  unfold chargeInteraction
  linarith

end ZeroEvolution
