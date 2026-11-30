/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactCarriers
import ZeroEvolution.ContactInverse
import ZeroEvolution.ContactTaylorHeights

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace ZeroEvolution

private theorem restrict_union_domination {m b : Measure ℂ} {A B : Set ℂ} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (h₁ : m.restrict A ≤ b.restrict A) (h₂ : m.restrict B ≤ b.restrict B) :
    m.restrict (A∪B) ≤ b.restrict (A∪B) := by
  have hB := Measure.restrict_mono (subset_refl Aᶜ) h₂
  rw [Measure.restrict_restrict ha.compl,Measure.restrict_restrict ha.compl] at hB
  have hd : Disjoint A (Aᶜ∩B) := disjoint_compl_right.mono_right inter_subset_left
  have he : A ∪ (Aᶜ ∩ B) = A∪B := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  have h := add_le_add h₁ hB
  rwa [← Measure.restrict_union hd (ha.compl.inter hb),← Measure.restrict_union hd (ha.compl.inter hb),he] at h

/-- Local compact comparison needed on one finite contact branch. -/
def CompactContactComparison (m u input : FiniteMeasure ℂ) : Prop :=
  ∀ {K : Set ℂ}, IsCompact K → ∀ {b c s : ℝ},
    (∀ z ∈ K, (b:EReal) ≤ canonicalPotential m z) →
    (∀ z ∈ K, (c:EReal) ≤ canonicalPotential u z) →
    (∀ z ∈ K, canonicalPotential m z = canonicalPotential u z+(s:EReal)) →
    ∃ σ : Measure ℂ, (input:Measure ℂ) ⟂ₘ σ ∧ (m:Measure ℂ).restrict K ≤ (u:Measure ℂ).restrict K+σ

private theorem finite_branch_domination {m u input : FiniteMeasure ℂ} {base : Measure ℂ}
    (hinput : CompactContactComparison m u input) (hu : (u:Measure ℂ) ≤ base)
    (hdom : (m:Measure ℂ) ≤ base+(input:Measure ℂ)) (s : ℝ) :
    let A := {z | canonicalPotential m z = canonicalPotential u z+(s:EReal) ∧ canonicalPotential m z ≠ ⊥}
    (m:Measure ℂ).restrict A ≤ base.restrict A := by
  intro A
  let S (n : ℕ) := A ∩ {z | ((-(n:ℝ):ℝ):EReal) ≤ canonicalPotential m z} ∩
    {z | ((-(n:ℝ):ℝ):EReal) ≤ canonicalPotential u z}
  have hm := (canonicalPotential_upperSemicontinuous m).measurable
  have humeas := (canonicalPotential_upperSemicontinuous u).measurable
  have hA : MeasurableSet A := (measurableSet_eq_fun hm (canonical_shift_upperSemicontinuous u s).measurable).inter
    (measurableSet_eq_fun hm measurable_const).compl
  have hs (n : ℕ) : MeasurableSet (S n) := (hA.inter (measurableSet_le measurable_const hm)).inter (measurableSet_le measurable_const humeas)
  have hmon : Monotone S := by
    intro i j hij z hz
    have hle : ((-(j:ℝ):ℝ):EReal) ≤ ((-(i:ℝ):ℝ):EReal) := EReal.coe_le_coe_iff.mpr (neg_le_neg (Nat.cast_le.mpr hij))
    exact ⟨⟨hz.1.1,hle.trans hz.1.2⟩,hle.trans hz.2⟩
  have he : A = ⋃ i, S i := by
    apply subset_antisymm
    · intro z hz
      have h₁ := hz.2
      have h₂ : canonicalPotential u z ≠ ⊥ := by intro hb; exact h₁ (by simpa [hb] using hz.1)
      obtain ⟨n,hn⟩ := exists_nat_ge (max (-(canonicalPotential m z).toReal) (-(canonicalPotential u z).toReal))
      have bound (ρ : FiniteMeasure ℂ) (hh : canonicalPotential ρ z ≠ ⊥) (hle : -(canonicalPotential ρ z).toReal ≤ n) :
          ((-(n:ℝ):ℝ):EReal) ≤ canonicalPotential ρ z := by
        rw [← EReal.coe_toReal (canonicalPotential_ne_top ρ z) hh,EReal.coe_le_coe_iff]; linarith
      exact mem_iUnion.mpr ⟨n,⟨hz,bound m h₁ ((le_max_left ..).trans hn)⟩,bound u h₂ ((le_max_right ..).trans hn)⟩
    · exact iUnion_subset fun n z hz => hz.1.1
  have hcmp (n : ℕ) : (m:Measure ℂ).restrict (S n) ≤ base.restrict (S n) := by
    apply restrict_le_of_compact_singular_errors hdom (hs n)
    intro K hKS hK
    obtain ⟨σ,hσ,h⟩ := hinput hK
      (fun z hz => (hKS hz).1.2) (fun z hz => (hKS hz).2) (fun z hz => (hKS hz).1.1.1)
    exact ⟨σ,hσ,h.trans (add_le_add_left (Measure.restrict_mono (subset_refl K) hu) _)⟩
  apply Measure.le_iff.mpr
  intro T hT
  rw [he,Measure.restrict_iUnion_apply_eq_iSup hmon.directed_le hT,Measure.restrict_iUnion_apply_eq_iSup hmon.directed_le hT]
  exact iSup_mono fun n => hcmp n T

/-- Local compact comparison on the two finite branches, together with the
inverse maximum principle on the polar locus, bounds the full charge. -/
theorem maximum_charge_of_compact_contacts (m u v μ : FiniteMeasure ℂ) (cM cA cB : ℝ)
    (hu : CompactContactComparison m u μ) (hv : CompactContactComparison m v μ)
    (hMA : ∀ᵐ z : ℂ, normalizedPotential m z+cM = max (normalizedPotential u z+cA) (normalizedPotential v z+cB))
    (hdom : (m:Measure ℂ) ≤ (u:Measure ℂ)+(v:Measure ℂ)+(μ:Measure ℂ)) :
    (m:Measure ℂ) ≤ (u:Measure ℂ)+(v:Measure ℂ) := by
  let base := (u:Measure ℂ)+(v:Measure ℂ)
  let P := {z | canonicalPotential m z = ⊥}
  let A (ρ : FiniteMeasure ℂ) (s : ℝ) := {z | canonicalPotential m z = canonicalPotential ρ z+(s:EReal) ∧ canonicalPotential m z ≠ ⊥}
  have hP : MeasurableSet P := measurableSet_eq_fun (canonicalPotential_upperSemicontinuous m).measurable measurable_const
  have hA (ρ : FiniteMeasure ℂ) (s : ℝ) : MeasurableSet (A ρ s) :=
    (measurableSet_eq_fun (canonicalPotential_upperSemicontinuous m).measurable (canonical_shift_upperSemicontinuous ρ s).measurable).inter hP.compl
  have hlow : ∀ᵐ z : ℂ, normalizedPotential u z ≤ normalizedPotential m z+(cM-cA) := by
    filter_upwards [hMA] with z hz; linarith [le_max_left (normalizedPotential u z+cA) (normalizedPotential v z+cB)]
  have hpolar := inverse_maximum_on_polar hlow hP m (fun _ hz => hz)
  have hcover : Pᶜ ⊆ A u (cA-cM) ∪ A v (cB-cM) := by
    intro z hz
    have hmax := canonical_shift_le_max (hMA.mono fun _ he => he.le) z
    have hle (ρ : FiniteMeasure ℂ) (s : ℝ) (ha : ∀ᵐ y : ℂ, normalizedPotential ρ y+s ≤ normalizedPotential m y+cM) :
        canonicalPotential ρ z+(s:EReal) ≤ canonicalPotential m z+(cM:EReal) := by
      simpa only [max_self] using canonical_shift_le_max (u := m) (v := m) (a := cM) (b := cM)
        (ha.mono fun y h => by simpa only [max_self] using h) z
    have eqn (ρ : FiniteMeasure ℂ) (c : ℝ) (h : canonicalPotential m z+(cM:EReal)=canonicalPotential ρ z+(c:EReal)) :
        z ∈ A ρ (c-cM) := by
      refine ⟨?_,hz⟩
      simpa only [add_assoc,← EReal.coe_add,add_neg_cancel, EReal.coe_zero,add_zero,← sub_eq_add_neg] using
        congrArg (fun q : EReal => q+((-cM:ℝ):EReal)) h
    rcases le_max_iff.mp hmax with h|h
    · exact Or.inl (eqn u cA (le_antisymm h (hle u cA (hMA.mono fun y e => (le_max_left ..).trans e.ge))))
    · exact Or.inr (eqn v cB (le_antisymm h (hle v cB (hMA.mono fun y e => (le_max_right ..).trans e.ge))))
  exact measure_le_of_contact_cover hP hcover
    (hpolar.trans (Measure.restrict_mono (subset_refl P) (Measure.le_add_right le_rfl)))
    (restrict_union_domination (hA _ _) (hA _ _)
      (finite_branch_domination hu (Measure.le_add_right le_rfl) hdom _) (finite_branch_domination hv (Measure.le_add_left le_rfl) hdom _))

end ZeroEvolution
