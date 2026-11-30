/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ObstacleProbePairing
import ZeroEvolution.ContactContinuity
import ZeroEvolution.HeatTransferAtom

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

private theorem normalize_subcharge {μ : FiniteMeasure ℂ} {K T : Set ℂ} (hTK : T ⊆ K)
    (hc : IsCompact T) (hp : 0 < (μ:Measure ℂ) T) {U : ℂ → ℝ}
    (hU : Continuous U) (hu : ∀ w, canonicalPotential (μ.restrict T) w=(U w:EReal)) :
    ∃ η : FiniteMeasure ℂ, IsObstacleProbe K η ∧ ∀ᵐ z ∂(η:Measure ℂ), z ∈ T := by
  let ν := μ.restrict T
  have hn : ν ≠ 0 := by
    intro e
    have hh := congrArg (fun v : FiniteMeasure ℂ => (v:Measure ℂ) univ) e
    change (μ:Measure ℂ).restrict T univ=(0:Measure ℂ) univ at hh
    simpa [Measure.restrict_apply_univ,hp.ne'] using hh
  let η := ν.normalize.toFiniteMeasure
  have hscale : η=ν.mass⁻¹ • ν := ν.normalize_eq_inv_mass_smul_of_nonzero hn
  have hm : 0 < ν.mass⁻¹ := inv_pos.mpr (pos_iff_ne_zero.mpr (ν.mass_nonzero_iff.mpr hn))
  have hs : ∀ᵐ z ∂(η:Measure ℂ), z ∈ T := by
    rw [hscale,FiniteMeasure.toMeasure_smul]
    exact Measure.ae_smul_measure (ae_restrict_mem (μ := (μ:Measure ℂ)) hc.measurableSet) _
  refine ⟨η,⟨?_,hs.mono fun _ hx => hTK hx,?_⟩,hs⟩
  · apply NNReal.eq
    change (ν.normalize:Measure ℂ).real univ = 1
    exact measureReal_univ_eq_one
  · refine ⟨fun z => (ν.mass⁻¹:ℝ≥0)*U z,continuous_const.mul hU,?_⟩
    intro z
    rw [hscale,canonicalPotential_smul_positive ν z hm,hu]
    exact (EReal.coe_mul ..).symm

theorem exists_probe_on_finite_carrier {μ : FiniteMeasure ℂ} {K : Set ℂ} (hK : MeasurableSet K)
    (hpos : 0 < (μ:Measure ℂ) K) (hf : ∀ z ∈ K, canonicalPotential μ z ≠ ⊥) :
    ∃ η : FiniteMeasure ℂ, IsObstacleProbe K η := by
  obtain ⟨T,hT,hc,hp,U,hU,hu⟩ := exists_compact_continuous_subcharge hK hpos hf
  obtain ⟨η,hη,_⟩ := normalize_subcharge hT hc hp hU hu
  exact ⟨η,hη⟩

/-- Every carrier of positive mass for a compact charge of finite potential
almost everywhere supports a probability with continuous potential. -/
theorem exists_probe_on_positive {μ : FiniteMeasure ℂ} {K A : Set ℂ} (hK : MeasurableSet K)
    (hA : MeasurableSet A) (hpos : 0 < (μ:Measure ℂ) A)
    (hk : ∀ᵐ z ∂(μ:Measure ℂ), z ∈ K) (hf : ∀ᵐ z ∂(μ:Measure ℂ), canonicalPotential μ z ≠ ⊥) :
    ∃ η : FiniteMeasure ℂ, IsObstacleProbe K η ∧ ∀ᵐ z ∂(η:Measure ℂ), z ∈ A := by
  let S := (A ∩ K) ∩ {z | canonicalPotential μ z ≠ ⊥}
  have hS : MeasurableSet S := (hA.inter hK).inter
    (measurableSet_eq_fun (canonicalPotential_upperSemicontinuous μ).measurable measurable_const).compl
  have he : A =ᵐ[(μ:Measure ℂ)] S := by
    filter_upwards [hk,hf] with w hw hp
    change (w ∈ A) = ((w ∈ A ∧ w ∈ K) ∧ canonicalPotential μ w ≠ ⊥)
    exact propext ⟨fun ha => ⟨⟨ha,hw⟩,hp⟩,fun h => h.1.1⟩
  obtain ⟨T,hT,hc,hp,U,hU,hu⟩ := exists_compact_continuous_subcharge hS
    ((measure_congr he) ▸ hpos) (fun _ h => h.2)
  obtain ⟨η,hη,hs⟩ := normalize_subcharge (K := K) (T := T) (fun x hx => (hT hx).1.2) hc hp hU hu
  exact ⟨η,hη,hs.mono fun x hx => (hT hx).1.1⟩

private theorem probe_order {μ : FiniteMeasure ℂ} {K : Set ℂ} (hK : MeasurableSet K)
    (hs : ∀ᵐ w ∂(μ:Measure ℂ), w ∈ K) (hf : ∀ᵐ w ∂(μ:Measure ℂ), canonicalPotential μ w ≠ ⊥)
    {f g : ℂ → ℝ} (hmf : Measurable f) (hmg : Measurable g)
    (h : ∀ η : FiniteMeasure ℂ, IsObstacleProbe K η →
      Integrable f (η:Measure ℂ) ∧ Integrable g (η:Measure ℂ) ∧ (∫ z,f z ∂(η:Measure ℂ)) = ∫ z,g z ∂(η:Measure ℂ)) :
    f ≤ᵐ[(μ:Measure ℂ)] g := by
  apply ae_iff.mpr
  by_contra hn
  obtain ⟨η,hη,hgt⟩ := exists_probe_on_positive hK (measurableSet_le hmf hmg).compl (pos_iff_ne_zero.mpr hn) hs hf
  haveI : IsProbabilityMeasure (η:Measure ℂ) := ⟨by rw [← FiniteMeasure.ennreal_mass,hη.mass]; simp⟩
  obtain ⟨hi,hj,he⟩ := h η hη
  have hge : g ≤ᵐ[(η:Measure ℂ)] f := hgt.mono fun z hz => (lt_of_not_ge (show ¬ f z ≤ g z from hz)).le
  have hh := (integral_eq_iff_of_ae_le hj hi hge).mp he.symm
  obtain ⟨z,hz,heq⟩ := (hgt.and hh).exists
  exact hz heq.ge

/-- Equality against continuous-potential probes detects measurable functions
pointwise almost everywhere for every compactly supported nonpolar charge. -/
theorem ae_eq_of_obstacle_probes {μ : FiniteMeasure ℂ} {K : Set ℂ} (hK : MeasurableSet K)
    (hs : ∀ᵐ w ∂(μ:Measure ℂ), w ∈ K) (hf : ∀ᵐ w ∂(μ:Measure ℂ), canonicalPotential μ w ≠ ⊥)
    {f g : ℂ → ℝ} (hmf : Measurable f) (hmg : Measurable g)
    (h : ∀ η : FiniteMeasure ℂ, IsObstacleProbe K η →
      Integrable f (η:Measure ℂ) ∧ Integrable g (η:Measure ℂ) ∧ (∫ z,f z ∂(η:Measure ℂ)) = ∫ z,g z ∂(η:Measure ℂ)) :
    f =ᵐ[(μ:Measure ℂ)] g :=
  (probe_order hK hs hf hmf hmg h).antisymm (probe_order hK hs hf hmg hmf
    (fun η hη => ⟨(h η hη).2.1,(h η hη).1,(h η hη).2.2.symm⟩))

theorem IsCompactObstacleSweep.difference_constant {K : Set ℂ} (hK : IsCompact K) {input source τ η₀ : FiniteMeasure ℂ}
    (h : IsCompactObstacleSweep K input source τ) (hη₀ : IsObstacleProbe K η₀) :
    ∃ c : ℝ, ∀ ξ : FiniteMeasure ℂ, (∀ᵐ w ∂(ξ:Measure ℂ), w ∈ K) →
      (∀ᵐ w ∂(ξ:Measure ℂ), canonicalPotential ξ w ≠ ⊥) →
      ∀ᵐ w ∂(ξ:Measure ℂ), normalizedPotential τ w-normalizedPotential source w=c := by
  let f (w : ℂ) := normalizedPotential τ w-normalizedPotential source w
  let c := ∫ w,f w ∂(η₀:Measure ℂ)
  refine ⟨c,fun ξ hs hf => ?_⟩
  apply ae_eq_of_obstacle_probes hK.measurableSet hs hf
    ((measurable_normalizedPotential τ).sub (measurable_normalizedPotential source)) measurable_const
  intro η hη
  have hm : (η:Measure ℂ).real univ = 1 := by change (η.mass:ℝ)=1; exact_mod_cast hη.mass
  refine ⟨(obstacle_probe_pairing hK hη τ).1.sub (obstacle_probe_pairing hK hη source).1,integrable_const _,?_⟩
  rw [integral_const,hm,one_smul]
  exact h.probe_difference hK hη hη₀

end ZeroEvolution
