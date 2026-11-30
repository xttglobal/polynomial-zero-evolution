/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HarmonicMeasure
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
open MeasureTheory Set
namespace ZeroEvolution

/-- Two one-sided measure errors on mutually singular carriers disappear when
the inequalities are restricted to their complementary measurable carriers. -/
theorem cancel_singular_charge_errors {α : Type*} [MeasurableSpace α]
    {m b μ σ : Measure α} (h₁ : m ≤ b+μ) (h₂ : m ≤ b+σ) (hs : μ ⟂ₘ σ) : m ≤ b := by
  have hA := Measure.restrict_mono (subset_refl hs.nullSet) h₁
  have hB := Measure.restrict_mono (subset_refl hs.nullSetᶜ) h₂
  rw [Measure.restrict_add, hs.restrict_nullSet, add_zero] at hA
  rw [Measure.restrict_add, hs.restrict_compl_nullSet, add_zero] at hB
  simpa only [Measure.restrict_add_restrict_compl hs.measurableSet_nullSet] using add_le_add hA hB

/-- Compact obstacles can be chosen after the set on which a contact charge
is tested. Each obstacle may have its own exceptional measure, singular to the
fixed input. Inner regularity transfers the resulting bounds to the whole
measurable contact set. -/
theorem restrict_le_of_compact_singular_errors {m b μ : Measure ℂ} [IsFiniteMeasure m]
    (hdom : m ≤ b+μ) {F : Set ℂ} (hF : MeasurableSet F)
    (hK : ∀ K ⊆ F, IsCompact K → ∃ σ : Measure ℂ, μ ⟂ₘ σ ∧ m.restrict K ≤ b.restrict K + σ) :
    m.restrict F ≤ b.restrict F := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,
    (hA.inter hF).measure_eq_iSup_isCompact_of_ne_top (measure_ne_top m (A ∩ F))]
  apply iSup_le
  intro K
  apply iSup_le
  intro hKA
  apply iSup_le
  intro hc
  obtain ⟨σ,hσ,hms⟩ := hK K (hKA.trans inter_subset_right) hc
  have h₁ : m.restrict K ≤ b.restrict K+μ := by
    have h := Measure.restrict_mono (subset_refl K) hdom
    rw [Measure.restrict_add] at h
    exact h.trans (add_le_add_right Measure.restrict_le_self _)
  have hh := cancel_singular_charge_errors h₁ hms hσ
  have hcmp := hh univ
  simpa only [Measure.restrict_apply_univ] using hcmp.trans (by simpa using measure_mono (μ := b) hKA)

/-- The two measurable contact branches can overlap. Applying the second
comparison only on the complement of the first gives the global charge bound. -/
theorem measure_le_of_contact_cover {m b : Measure ℂ} {A B : Set ℂ}
    (ha : MeasurableSet A) (hcover : Aᶜ ⊆ B)
    (h₁ : m.restrict A ≤ b.restrict A) (h₂ : m.restrict B ≤ b.restrict B) : m ≤ b := by
  have h := Measure.restrict_mono (subset_refl Aᶜ) h₂
  rw [Measure.restrict_restrict ha.compl,Measure.restrict_restrict ha.compl,inter_eq_left.mpr hcover] at h
  simpa only [Measure.restrict_add_restrict_compl ha] using add_le_add h₁ h

/-- The abstract measure assembly in the contact argument. Every carrier is
the harmonic measure of its own domain and pole; their countable sum may be
infinite. The analytic inputs are explicit bounds on the separate errors. -/
theorem contact_measure_assembly {ι : Type*} [Countable ι]
    {m u v μ σ : Measure ℂ} (hμ : SingularToHarmonicMeasure μ)
    (Ω : ι → Set ℂ) (a : ι → ℂ) (ω : ι → ProbabilityMeasure ℂ)
    (ho : ∀ i, IsOpen (Ω i)) (hc : ∀ i, IsConnected (Ω i))
    (hb : ∀ i, Bornology.IsBounded (Ω i)) (hp : ∀ i, a i ∈ Ω i)
    (hw : ∀ i, IsHarmonicMeasure (Ω i) (a i) (ω i))
    (hσ : σ ≪ Measure.sum (fun i => (ω i : Measure ℂ)))
    (hlattice : m ≤ u ⊔ v ⊔ μ) (hsweep : m ≤ u+v+σ) : m ≤ u + v := by
  have hsing : μ ⟂ₘ Measure.sum (fun i => (ω i : Measure ℂ)) :=
    Measure.MutuallySingular.sum_right.mpr fun i => hμ (Ω i) (ho i) (hc i) (hb i) (a i) (hp i) (ω i) (hw i)
  apply cancel_singular_charge_errors (μ := μ) (σ := σ) _ hsweep (hsing.mono_ac Measure.AbsolutelyContinuous.rfl hσ)
  apply hlattice.trans
  exact sup_le (Measure.le_add_right (sup_le (Measure.le_add_right le_rfl)
    (Measure.le_add_left le_rfl))) (Measure.le_add_left le_rfl)

end ZeroEvolution
