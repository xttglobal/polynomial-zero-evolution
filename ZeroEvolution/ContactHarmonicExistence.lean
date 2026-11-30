/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPerronLinear
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

noncomputable section
open Filter Set Real Metric MeasureTheory InnerProductSpace CompactlySupportedContinuousMap
open scoped Topology BoundedContinuousFunction CompactlySupported ENNReal
namespace ZeroEvolution

private theorem upperPerron_eq_of_boundary_eq {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {a : ℂ} (ha : a ∈ Ω) {f g : ℂ →ᵇ ℝ} (he : EqOn f g (frontier Ω)) :
    upperPerron Ω a f = upperPerron Ω a g :=
  le_antisymm (upperPerron_mono ho hb ha (fun _ hx => (he hx).le))
    (upperPerron_mono ho hb ha (fun _ hx => (he hx).symm.le))

/-- Ordinary harmonic measure exists at every pole of every bounded open
planar set. The positive Perron functional acts on continuous functions of
the compact frontier, where Riesz representation yields the boundary law. -/
theorem exists_harmonicMeasure {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {a : ℂ} (ha : a ∈ Ω) : ∃ ω : ProbabilityMeasure ℂ, IsHarmonicMeasure Ω a ω := by
  classical
  let K := frontier Ω
  have hK : IsClosed K := isClosed_frontier
  letI : CompactSpace K := isCompact_iff_compactSpace.mp
    (hb.isCompact_closure.of_isClosed_subset hK frontier_subset_closure)
  let L := upperPerronLinear ho hb ha
  have eqL {f g : ℂ →ᵇ ℝ} (he : EqOn f g K) : L f = L g := upperPerron_eq_of_boundary_eq ho hb ha he
  have hext (g : C_c(K,ℝ)) : ∃ f : ℂ →ᵇ ℝ, ∀ x : K, f x = g x := by
    obtain ⟨f,_,he⟩ := g.toBoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
      hK.isClosedEmbedding_subtypeVal
    exact ⟨f,fun x => congrFun he x⟩
  choose ext he using hext
  let Λ : C_c(K,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => L (ext g)
      map_add' := fun g h => by
        rw [← map_add]
        apply eqL
        intro x hx
        change ext (g+h) x = ext g x+ext h x
        rw [he (g+h) ⟨x,hx⟩,he g ⟨x,hx⟩,he h ⟨x,hx⟩] <;> rfl
      map_smul' := fun t g => by
        rw [← map_smul]
        apply eqL
        intro x hx
        change ext (t • g) x = t • ext g x
        rw [he (t • g) ⟨x,hx⟩,he g ⟨x,hx⟩] <;> rfl
      monotone' := fun g h hgh => upperPerron_mono ho hb ha fun x hx => by
        change ext g x ≤ ext h x
        rw [he g ⟨x,hx⟩,he h ⟨x,hx⟩]; exact hgh _ }
  let ν := RealRMK.rieszMeasure Λ
  have hi (f : ℂ →ᵇ ℝ) : ∫ x : K, f x ∂ν = L f := by
    let g : C_c(K,ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv
      (⟨fun x : K => f x,f.continuous.comp continuous_subtype_val⟩ : C(K,ℝ))
    calc ∫ x : K, f x ∂ν = Λ g := RealRMK.integral_rieszMeasure Λ g
         _ = L f := eqL fun _ hx => he g ⟨_,hx⟩
  have hu : ν univ = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    have h := hi (BoundedContinuousFunction.const ℂ 1)
    change (∫ _ : K, (1:ℝ) ∂ν) = upperPerron Ω a (BoundedContinuousFunction.const ℂ 1) at h
    simpa [upperPerron_const ho hb ha,Measure.real] using h
  letI : IsProbabilityMeasure ν := ⟨hu⟩
  let ω : ProbabilityMeasure ℂ := ⟨ν.map (Subtype.val : K → ℂ),ν.isProbabilityMeasure_map
    continuous_subtype_val.aemeasurable⟩
  refine ⟨ω,?_,fun f => ?_⟩
  · change ν.map (Subtype.val : K → ℂ) Kᶜ = 0
    rw [Measure.map_apply measurable_subtype_coe hK.measurableSet.compl]
    simp
  · change ((∫ x, (f x : ℝ) ∂ν.map (Subtype.val : K → ℂ) : ℝ):EReal) = _
    rw [integral_map continuous_subtype_val.aemeasurable f.continuous.aestronglyMeasurable,hi]
    exact ereal_upperPerron ho hb ha f

end ZeroEvolution
