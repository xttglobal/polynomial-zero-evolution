/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.EnclosingSeparator
import ZeroEvolution.DerivativeBarrier

noncomputable section
open Filter Set Metric Real MeasureTheory
open scoped Topology
namespace ZeroEvolution

/-- The two contact heights give admissible enclosing curves at every
strictly larger height. The low branch is constant near infinity, while
the divided high branch has its minimum at the center. -/
theorem derivativeBarrier_le_of_contact_heights (μ : FiniteMeasure ℂ) (w : ℂ) (t C : ℝ)
    (l g : ℂ → EReal) (hl : ∀ z ≠ w, UpperSemicontinuousAt l z) (hg : UpperSemicontinuous g)
    (hw : g w ≤ (C:EReal)) (hmin : ∀ z ≠ w, min (l z) (g z) ≤ (C:EReal))
    (hfar : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → l z ≤ (C:EReal))
    (hphase : ∀ z ≠ w, canonicalPotential μ z-((t*log ‖z-w‖:ℝ):EReal) ≤ max (l z) (g z)) :
    derivativeBarrier μ w t ≤ (C:EReal) := by
  by_contra! hn
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hn
  let K := {z : ℂ | z=w ∨ (b:EReal) ≤ l z}
  let F := {z : ℂ | (b:EReal) ≤ g z}
  have hK : IsClosed K := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzw : z ≠ w := fun he => hz (Or.inl he)
    have hlt : l z < (b:EReal) := lt_of_not_ge (fun h => hz (Or.inr h))
    filter_upwards [isOpen_ne.mem_nhds hzw,(hl z hzw) _ hlt] with z' hn' hl'
    exact fun he => he.elim hn' hl'.not_ge
  obtain ⟨R,hR⟩ := hfar
  have hKb : Bornology.IsBounded K := isBounded_iff_forall_norm_le.mpr ⟨max R ‖w‖,fun z hz => by
    rcases hz with rfl|hz
    · exact le_max_right .. 
    · apply (le_max_left R ‖w‖).trans'
      by_contra! h
      exact (hb.not_ge (hz.trans (hR z h.le)))⟩
  have hF : IsClosed F := hg.isClosed_preimage _
  have hsep : Disjoint K F := Set.disjoint_left.mpr fun z hz hF => by
    rcases hz with rfl|hlz
    · exact hb.not_ge (hF.trans hw)
    · by_cases h : z=w
      · exact hb.not_ge (hF.trans (h ▸ hw))
      · exact hb.not_ge ((le_min hlz hF).trans (hmin z h))
  obtain ⟨γ,hγ⟩ := exists_enclosing_separator (isCompact_of_isClosed_isBounded hK hKb) hF hsep (Or.inl rfl : w ∈ K)
  apply hb'.not_ge
  apply iInf_le_of_le γ
  apply iSup_le
  intro u
  let z := w+γ.path u
  have hno := hγ u
  have hz : z ≠ w := fun h => hno (Or.inl (Or.inl h))
  have hh := hphase z hz
  rw [show z-w=γ.path u by dsimp [z]; abel] at hh
  apply hh.trans (max_le ?_ ?_)
  · exact (lt_of_not_ge fun h => hno (Or.inl (Or.inr h))).le
  · exact (lt_of_not_ge fun h => hno (Or.inr h)).le

/-- A single circle of low height bounds the inner obstacle. The exterior
of that circle can then be included in the outer obstacle. -/
theorem derivativeBarrier_le_of_contact_circle (μ : FiniteMeasure ℂ) (w : ℂ) (t C : ℝ)
    (l g : ℂ → EReal) (hl : ∀ z ≠ w, UpperSemicontinuousAt l z) (hg : UpperSemicontinuous g)
    (hw : g w ≤ (C:EReal)) (hmin : ∀ z ≠ w, min (l z) (g z) ≤ (C:EReal))
    {R : ℝ} (hR : 0 < R) (hcirc : ∀ z ∈ sphere w R, l z ≤ (C:EReal))
    (hphase : ∀ z ≠ w, canonicalPotential μ z-((t*log ‖z-w‖:ℝ):EReal) ≤ max (l z) (g z)) :
    derivativeBarrier μ w t ≤ (C:EReal) := by
  by_contra! hn
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hn
  let A := {z : ℂ | z=w ∨ (b:EReal) ≤ l z}
  let K := A ∩ closedBall w R
  let F := {z : ℂ | (b:EReal) ≤ g z} ∪ (ball w R)ᶜ
  have hA : IsClosed A := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzw : z ≠ w := fun he => hz (Or.inl he)
    have hlt : l z < (b:EReal) := lt_of_not_ge (fun h => hz (Or.inr h))
    filter_upwards [isOpen_ne.mem_nhds hzw,(hl z hzw) _ hlt] with z' hn' hl'
    exact fun he => he.elim hn' hl'.not_ge
  have hK : IsCompact K := (isCompact_closedBall w R).inter_left hA
  have hF : IsClosed F := (hg.isClosed_preimage _).union isOpen_ball.isClosed_compl
  have hball (z : ℂ) (hz : z ∈ K) : z ∈ ball w R := by
    by_contra h
    have hs : z ∈ sphere w R := le_antisymm hz.2 (le_of_not_gt h)
    rcases hz.1 with rfl|he
    · exact hR.ne (by simpa using hs)
    · exact hb.not_ge (he.trans (hcirc z hs))
  have hsep : Disjoint K F := Set.disjoint_left.mpr fun z hz hF => by
    rcases hF with hgz|h
    · by_cases h : z=w
      · subst z; exact hb.not_ge (hgz.trans hw)
      · exact hb.not_ge ((le_min (hz.1.resolve_left h) hgz).trans (hmin z h))
    · exact h (hball z hz)
  obtain ⟨γ,hγ⟩ := exists_enclosing_separator hK hF hsep
    (show w ∈ K from ⟨Or.inl rfl,mem_closedBall_self hR.le⟩)
  apply hb'.not_ge
  apply iInf_le_of_le γ
  apply iSup_le
  intro u
  let z := w+γ.path u
  have hno := hγ u
  have hballz : z ∈ ball w R := Classical.byContradiction fun h => hno (Or.inr (Or.inr h))
  have hnA : z ∉ A := fun h => hno (Or.inl ⟨h,ball_subset_closedBall hballz⟩)
  have hh := hphase z (fun h => hnA (Or.inl h))
  rw [show z-w=γ.path u by dsimp [z]; abel] at hh
  exact hh.trans (max_le (lt_of_not_ge (fun h => hnA (Or.inr h))).le
    (lt_of_not_ge (fun h => hno (Or.inr (Or.inl h)))).le)

end ZeroEvolution
