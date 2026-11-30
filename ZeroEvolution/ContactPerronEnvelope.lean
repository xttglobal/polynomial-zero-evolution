/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactDiskLifting
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
open Classical Filter Set Metric Real MeasureTheory InnerProductSpace
open scoped Topology

namespace ZeroEvolution

/-- A pointwise lower envelope of continuous functions on the plane can be
attained as the limit of one decreasing sequence when the family is closed
under pairwise minima. A countable cover of the union of strict epigraphs
selects the same sequence at all evaluation points. -/
theorem continuous_envelope_decreasing_sequence {ι : Type*} [Nonempty ι]
    (u : ι → ℂ → ℝ) (hu : ∀ i, Continuous (u i)) (hm : ∀ i j, ∃ k, u k = min (u i) (u j))
    (hb : ∀ z, BddBelow (range fun i => u i z)) :
    ∃ v : ℕ → ι, Antitone (fun n => u (v n)) ∧ ∀ z,
      Tendsto (fun n => u (v n) z) atTop (𝓝 (⨅ i, u i z)) := by
  let E (i : ι) : Set (ℂ × ℝ) := {p | u i p.1 < p.2}
  have ho (i : ι) : IsOpen (E i) := isOpen_lt ((hu i).comp continuous_fst) continuous_snd
  obtain ⟨k,hk⟩ := eq_open_union_nat E ho
  choose infI hI using hm
  let v : ℕ → ι := Nat.rec (k 0) (fun n q => infI q (k (n+1)))
  have hsucc (n : ℕ) : u (v (n+1)) = min (u (v n)) (u (k (n+1))) := hI _ _
  have ha : Antitone (fun n => u (v n)) := antitone_nat_of_succ_le fun n => by
    rw [hsucc]; intro z; exact min_le_left ..
  have hvk (n : ℕ) : u (v n) ≤ u (k n) := by
    cases n with
    | zero => exact le_rfl
    | succ n => rw [hsucc]; intro z; exact min_le_right ..
  refine ⟨v,ha,fun z => ?_⟩
  have hsub : range (fun n => u (v n) z) ⊆ range (fun i => u i z) := by
    rintro _ ⟨n,rfl⟩; exact ⟨v n,rfl⟩
  have hb' := (hb z).mono hsub
  suffices h : (⨅ n, u (v n) z) = ⨅ i, u i z by
    rw [← h]; exact tendsto_atTop_ciInf (fun n m h => ha h z) hb'
  apply le_antisymm
  · apply le_ciInf
    intro i
    by_contra! hi
    have hz : (z,⨅ n, u (v n) z) ∈ ⋃ j, E j := mem_iUnion.mpr ⟨i,hi⟩
    rw [← hk] at hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact ((ciInf_le hb' n).trans (hvk n z)).not_gt hn
  · exact le_ciInf fun n => ciInf_le (hb z) (v n)

/-- Compactly supported modifications of a continuous supermean datum. -/
structure PerronModification (Ω : Set ℂ) (f : ℂ → ℝ) where
  value : ℂ → ℝ
  continuous : Continuous value
  supermean : SupermeanOn value Ω
  le_data : value ≤ f
  compact_change : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Ω ∧ EqOn value f Kᶜ

theorem PerronModification.exists_min {Ω : Set ℂ} {f : ℂ → ℝ}
    (u v : PerronModification Ω f) : ∃ q : PerronModification Ω f, q.value = min u.value v.value := by
  obtain ⟨K,hK,hKΩ,hu⟩ := u.compact_change
  obtain ⟨J,hJ,hJΩ,hv⟩ := v.compact_change
  have hc := u.continuous.min v.continuous
  refine ⟨⟨min u.value v.value,hc,?_,fun x => (min_le_left ..).trans (u.le_data x),
    ⟨K∪J,hK.union hJ,union_subset hKΩ hJΩ,?_⟩⟩,rfl⟩
  · intro c r hr hB
    apply le_min
    · exact (circleAverage_mono (hc.continuousOn.circleIntegrable hr.le)
        (u.continuous.continuousOn.circleIntegrable hr.le) (fun x _ => min_le_left ..)).trans (u.supermean c r hr hB)
    · exact (circleAverage_mono (hc.continuousOn.circleIntegrable hr.le)
        (v.continuous.continuousOn.circleIntegrable hr.le) (fun x _ => min_le_right ..)).trans (v.supermean c r hr hB)
  · intro x hx
    have h₁ := hu (show x ∉ K by exact fun h => hx (Or.inl h))
    have h₂ := hv (show x ∉ J by exact fun h => hx (Or.inr h))
    change min _ _ = _
    rw [h₁,h₂,min_self]

theorem PerronModification.exists_lift {Ω : Set ℂ} (ho : IsOpen Ω) {f : ℂ → ℝ}
    (u : PerronModification Ω f) {c : ℂ} {r : ℝ} (hr : 0 < r) (hB : closedBall c r ⊆ Ω) :
    ∃ q : PerronModification Ω f, q.value ≤ u.value ∧
      ∀ x s, 0 < s → closedBall x s ⊆ ball c r → circleAverage q.value x s = q.value x := by
  obtain ⟨v,hv,he,hle,hm,hmean⟩ := exists_supermean_disk_lift ho u.continuous u.supermean hr hB
  obtain ⟨K,hK,hsub,hKf⟩ := u.compact_change
  refine ⟨⟨v,hv,hm,hle.trans u.le_data,⟨K∪closedBall c r,hK.union (isCompact_closedBall _ _),union_subset hsub hB,?_⟩⟩,hle,hmean⟩
  intro x hx
  exact (he (show x ∉ ball c r from fun h => hx (Or.inr (ball_subset_closedBall h)))).trans
    (hKf (show x ∉ K from fun h => hx (Or.inl h)))

end ZeroEvolution
