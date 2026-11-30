/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactComponentHarnack
import ZeroEvolution.ContactBalayage
import ZeroEvolution.ContactHarmonicPolar

import ZeroEvolution.ContactHarmonicExistence
noncomputable section
open Classical MeasureTheory Set Metric Filter ProbabilityTheory
open scoped Topology ENNReal
namespace ZeroEvolution

/-- Ordinary harmonic measure in the component of the pole, extended by
zero outside the open set. -/
def openComponentMeasure {D : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D) (z : ℂ) : Measure ℂ :=
  if hz : z ∈ D then ((exists_harmonicMeasure ho.connectedComponentIn
    (hb.subset (connectedComponentIn_subset D z)) (mem_connectedComponentIn hz)).choose : Measure ℂ) else 0

theorem openComponentMeasure_eq {D : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D) {z : ℂ} (hz : z ∈ D) :
    ∃ ω : ProbabilityMeasure ℂ, IsHarmonicMeasure (connectedComponentIn D z) z ω ∧
      openComponentMeasure ho hb z = (ω:Measure ℂ) := by
  have hh := exists_harmonicMeasure ho.connectedComponentIn (hb.subset (connectedComponentIn_subset D z)) (mem_connectedComponentIn hz)
  exact ⟨hh.choose,hh.choose_spec,dif_pos hz⟩

theorem IsHarmonicMeasure.measure_unique {Ω : Set ℂ} {z : ℂ} {ω τ : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω z ω) (hτ : IsHarmonicMeasure Ω z τ) : (ω:Measure ℂ) = (τ:Measure ℂ) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact EReal.coe_eq_coe_iff.mp ((hω.perron f).trans (hτ.perron f).symm)

private theorem connectedComponent_of_point {D : Set ℂ} (C : Components D) {z : ℂ} (hz : z ∈ (C:Set ℂ)) :
    connectedComponentIn D z = (C : Set ℂ) := by
  rw [← sourceComponent C] at hz ⊢
  exact (connectedComponentIn_eq hz).symm

theorem measurable_openComponentMeasure {D : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D) :
    Measurable (openComponentMeasure ho hb) := by
  letI := countable_components ho
  have hm (C : Components D) : Measurable (fun z : (C:Set ℂ) => openComponentMeasure ho hb z) := by
    let ω (z : (C:Set ℂ)) := (exists_harmonicMeasure (component_open ho C) (hb.subset (component_subset C)) z.2).choose
    have hw (z : (C:Set ℂ)) : IsHarmonicMeasure (C:Set ℂ) z (ω z) := (exists_harmonicMeasure (component_open ho C) (hb.subset (component_subset C)) z.2).choose_spec
    have he : (fun z : (C:Set ℂ) => openComponentMeasure ho hb z) = fun z => (ω z:Measure ℂ) := by
      funext z
      obtain ⟨τ,hτ,h⟩ := openComponentMeasure_eq ho hb (component_subset C z.2)
      rw [connectedComponent_of_point C z.2] at hτ
      exact h.trans (hτ.measure_unique (hw _))
    rw [he]; exact measurable_harmonicMeasures (component_open ho C) (hb.subset (component_subset C)) ω hw
  have hout : Measurable (fun z : ↥(Dᶜ : Set ℂ) => openComponentMeasure ho hb z) := by
    have he : (fun z : ↥(Dᶜ : Set ℂ) => openComponentMeasure ho hb z) = fun _ => (0 : Measure ℂ) := by
      funext z
      exact dif_neg (show (z : ℂ) ∉ D from z.2)
    rw [he]
    exact measurable_const
  intro A hA
  let S := (openComponentMeasure ho hb) ⁻¹' A
  have h₁ (C : Components D) : MeasurableSet (S ∩ (C : Set ℂ)) := by
    have pre : MeasurableSet ((Subtype.val : ↥(C : Set ℂ) → ℂ) ⁻¹' S) := hm C hA
    simpa only [image_preimage_eq_inter_range,Subtype.range_coe] using
      (component_open ho C).measurableSet.subtype_image pre
  have h₂ : MeasurableSet (S ∩ Dᶜ) := by
    have pre : MeasurableSet ((Subtype.val : ↥(Dᶜ : Set ℂ) → ℂ) ⁻¹' S) := hout hA
    simpa only [image_preimage_eq_inter_range,Subtype.range_coe] using ho.measurableSet.compl.subtype_image pre
  have h₃ := MeasurableSet.iUnion h₁
  rw [← inter_iUnion,union_components] at h₃
  simpa only [← inter_union_distrib_left,union_compl_self,inter_univ] using h₃.union h₂

/-- A single countable sum of harmonic measures dominates all the component
measures for poles anywhere in a bounded open set. -/
theorem exists_openComponentMeasure_carrier {D : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {μ : Measure ℂ} (hμ : SingularToHarmonicMeasure μ) :
    ∃ σ : Measure ℂ, μ ⟂ₘ σ ∧ (∀ ρ : FiniteMeasure ℂ, σ {z | canonicalPotential ρ z = ⊥} = 0) ∧
      ∀ z, openComponentMeasure ho hb z ≪ σ := by
  letI := countable_components ho
  let ω (C : Components D) (z : (C : Set ℂ)) := (exists_harmonicMeasure (component_open ho C) (hb.subset (component_subset C)) z.2).choose
  have hw (C : Components D) (z : (C : Set ℂ)) : IsHarmonicMeasure (C:Set ℂ) z (ω C z) :=
    (exists_harmonicMeasure (component_open ho C) (hb.subset (component_subset C)) z.2).choose_spec
  let a (C : Components D) : (C : Set ℂ) := ⟨(component_nonempty C).choose,(component_nonempty C).choose_spec⟩
  let σ := Measure.sum fun C : Components D => (ω C (a C):Measure ℂ)
  have hc (C : Components D) : IsConnected (C : Set ℂ) := sourceComponent C ▸ isConnected_connectedComponentIn_iff.mpr (sourcePoint C).2
  refine ⟨σ,Measure.MutuallySingular.sum_right.mpr (fun C => hμ _ (component_open ho C) (hc C)
    (hb.subset (component_subset C)) _ (a C).2 _ (hw C _)),?_,?_⟩
  · intro ρ
    have hs : MeasurableSet {z | canonicalPotential ρ z = ⊥} :=
      (canonicalPotential_upperSemicontinuous ρ).measurable (measurableSet_singleton (⊥:EReal))
    dsimp only [σ]
    rw [Measure.sum_apply _ hs,ENNReal.tsum_eq_zero]
    exact fun C => (hw C (a C)).polar_null (component_open ho C) (hb.subset (component_subset C)) ρ (fun _ h => h)
  · intro z
    by_cases hz : z ∈ D
    · let C : Components D := ⟨connectedComponentIn D z,⟨⟨z,hz⟩,rfl⟩⟩
      let p : (C : Set ℂ) := ⟨z,mem_connectedComponentIn hz⟩
      obtain ⟨τ,hτ,he⟩ := openComponentMeasure_eq ho hb hz
      rw [he,hτ.measure_unique (hw C p)]
      exact (harmonicMeasure_absolutelyContinuous (component_open ho C) (hb.subset (component_subset C)) (hc C)
        (ω C) (hw C) p (a C)).trans (Measure.le_sum _ C).absolutelyContinuous
    · simp [openComponentMeasure,hz]

end ZeroEvolution
