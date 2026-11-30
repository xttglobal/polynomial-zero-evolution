/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactHarmonicKernel
import Mathlib.Topology.Connected.Clopen

noncomputable section
open Classical Filter Set Metric Real MeasureTheory
open scoped Topology ENNReal Function
namespace ZeroEvolution

/-- The equivalence class of ordinary harmonic measure is independent of the
pole in a connected bounded open set. The proof propagates local Harnack
domination through the connected pole space. -/
theorem harmonicMeasure_absolutelyContinuous {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (ω : Ω → ProbabilityMeasure ℂ) (hω : ∀ z : Ω, IsHarmonicMeasure Ω z (ω z))
    (a b : Ω) : (ω a : Measure ℂ) ≪ (ω b : Measure ℂ) := by
  letI : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hc
  have hloc (x : Ω) : ∀ᶠ y : Ω in 𝓝 x,
      ((ω y : Measure ℂ) ≪ (ω x : Measure ℂ)) ∧ ((ω x : Measure ℂ) ≪ (ω y : Measure ℂ)) := by
    obtain ⟨R,hR,hB⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds x.2)
    let r := R/4
    have hr : 0 < r := by dsimp [r]; positivity
    have hball := (continuous_subtype_val.tendsto x).eventually (closedBall_mem_nhds (x:ℂ) hr)
    filter_upwards [hball] with y hy
    have hrev : (x:ℂ) ∈ closedBall (y:ℂ) r := by simpa [mem_closedBall,dist_comm] using hy
    have hx2 : closedBall (x:ℂ) (2*r) ⊆ Ω := (closedBall_subset_closedBall (by dsimp [r]; linarith)).trans hB
    have hy2 : closedBall (y:ℂ) (2*r) ⊆ Ω := (closedBall_subset_closedBall' (by
      change dist (y:ℂ) (x:ℂ) ≤ r at hy; dsimp [r] at *; linarith)).trans hB
    refine ⟨(harmonicMeasure_harnack ho hb hr hx2 hy (hω y) (hω x)).absolutelyContinuous.trans
      Measure.smul_absolutelyContinuous, (harmonicMeasure_harnack ho hb hr hy2 hrev (hω x) (hω y)).absolutelyContinuous.trans
      Measure.smul_absolutelyContinuous⟩
  let S : Set Ω := {z | (ω z : Measure ℂ) ≪ (ω b : Measure ℂ)}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx =>
    (hloc x).mono fun _ hy => hy.1.trans hx
  have hclosed : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (hloc x).mono fun _ hy he => hx (hy.2.trans he)
  have hS : IsClopen S := ⟨isOpen_compl_iff.mp hclosed,hopen⟩
  have heq := hS.eq_univ ⟨b,Measure.AbsolutelyContinuous.rfl⟩
  exact (show a ∈ S from heq.symm ▸ mem_univ a)

abbrev Components (D : Set ℂ) := range (fun a : D => connectedComponentIn D (a : ℂ))

def sourcePoint {D : Set ℂ} (C : Components D) : D := C.property.choose

theorem sourceComponent {D : Set ℂ} (C : Components D) :
    connectedComponentIn D ((sourcePoint C : D) : ℂ) = (C : Set ℂ) := C.property.choose_spec

theorem component_open {D : Set ℂ} (ho : IsOpen D) (C : Components D) : IsOpen (C : Set ℂ) :=
  sourceComponent C ▸ ho.connectedComponentIn

theorem component_subset {D : Set ℂ} (C : Components D) : (C : Set ℂ) ⊆ D :=
  sourceComponent C ▸ connectedComponentIn_subset _ _

theorem component_nonempty {D : Set ℂ} (C : Components D) : (C : Set ℂ).Nonempty :=
  ⟨sourcePoint C,sourceComponent C ▸ mem_connectedComponentIn (sourcePoint C).2⟩

theorem component_disjoint (D : Set ℂ) : Pairwise (Disjoint on (fun C : Components D => (C : Set ℂ))) := by
  intro C E hne
  apply disjoint_left.mpr
  intro x hx hy
  change x ∈ (C : Set ℂ) at hx
  change x ∈ (E : Set ℂ) at hy
  rw [← sourceComponent C] at hx
  rw [← sourceComponent E] at hy
  exact hne (Subtype.ext ((sourceComponent C).symm.trans
    ((connectedComponentIn_eq hx).trans ((connectedComponentIn_eq hy).symm.trans (sourceComponent E)))))

theorem countable_components {D : Set ℂ} (ho : IsOpen D) : Countable (Components D) :=
  (component_disjoint D).countable_of_isOpen_disjoint (component_open ho) component_nonempty

theorem union_components (D : Set ℂ) : (⋃ C : Components D, (C : Set ℂ)) = D := by
  apply subset_antisymm (iUnion_subset component_subset)
  intro x hx
  exact mem_iUnion.mpr ⟨⟨connectedComponentIn D x,⟨⟨x,hx⟩,rfl⟩⟩,mem_connectedComponentIn hx⟩

end ZeroEvolution
