/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactDiskDirichlet

noncomputable section
open Classical Filter Set Metric Real MeasureTheory InnerProductSpace
open scoped Topology

namespace ZeroEvolution

/-- The circle supermean inequalities on the disks compactly contained in Ω. -/
def SupermeanOn (u : ℂ → ℝ) (Ω : Set ℂ) : Prop :=
  ∀ c r, 0 < r → closedBall c r ⊆ Ω → circleAverage u c r ≤ u c

private theorem local_comparison_on_disk {c : ℂ} {r : ℝ} {u v : ℂ → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (hbd : ∀ x ∈ sphere c r, v x ≤ u x)
    (hloc : ∀ x ∈ ball c r, ∃ s > 0, closedBall x s ⊆ ball c r ∧
      circleAverage u x s ≤ u x ∧ circleAverage v x s = v x) :
    ∀ x ∈ ball c r, v x ≤ u x := by
  intro z hz
  have hc := hu.sub hv
  apply sub_nonneg.mp
  apply local_supermean_nonneg isOpen_ball isBounded_ball hc.continuousOn.lowerSemicontinuousOn _ _ hz
  · intro x hx d hd
    have he := sub_nonneg.mpr (hbd x (frontier_ball_subset_sphere hx))
    exact (hc.continuousWithinAt.eventually (lt_mem_nhds (hd.trans_le he))).mono fun _ h => h.le
  · intro x hx
    obtain ⟨s,hs,hB,h₁,h₂⟩ := hloc x hx
    refine ⟨s,hs,hB,hc.continuousOn.circleIntegrable hs.le,?_⟩
    rw [circleAverage_sub (hu.continuousOn.circleIntegrable hs.le)
      (hv.continuousOn.circleIntegrable hs.le),h₂]
    exact sub_le_sub_right h₁ _

/-- For continuous functions the supermean property is local. It suffices to
test arbitrarily small circles at each point. -/
theorem supermeanOn_of_local {Ω : Set ℂ} {u : ℂ → ℝ} (hu : Continuous u)
    (hloc : ∀ x ∈ Ω, ∀ δ > 0, ∃ s > 0, s ≤ δ ∧ circleAverage u x s ≤ u x) :
    SupermeanOn u Ω := by
  intro c r hr hB
  obtain ⟨v,hv,hbd,hm⟩ := exists_disk_replacement hu c hr
  have hmean : circleAverage v c r = v c := by
    have he : EqOn (circleAverage v c) (fun _ => v c) (Ioo 0 r) := fun s hs =>
      hm c s hs.1 (closedBall_subset_ball hs.2)
    apply he.closure hv.circleAverage continuous_const
    rw [closure_Ioo hr.ne]; exact ⟨hr.le,le_rfl⟩
  have hz : ∀ x ∈ sphere c r, x ∉ ball c r := fun x hx h => (lt_irrefl r) (hx ▸ h)
  have he : circleAverage u c r = circleAverage v c r := by
    apply circleAverage_congr_sphere
    intro z hzc
    rw [abs_of_pos hr] at hzc
    exact (hbd (hz z hzc)).symm
  rw [he,hmean]
  apply local_comparison_on_disk hu hv (fun x hx => (hbd (hz x hx)).le) _ c (mem_ball_self hr)
  intro x hx
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  obtain ⟨s,hs,hsδ,hsm⟩ := hloc x (hB (ball_subset_closedBall hx)) δ hδ
  have hsub := (closedBall_subset_closedBall hsδ).trans hd
  exact ⟨s,hs,hsub,hsm,hm x s hs hsub⟩

/-- Harmonic modification of a continuous supermean function on one interior
disk. It decreases the function there, agrees with it everywhere outside,
and preserves the supermean inequalities throughout the original domain. -/
theorem exists_supermean_disk_lift {Ω : Set ℂ} (ho : IsOpen Ω) {u : ℂ → ℝ} (hu : Continuous u)
    (hsuper : SupermeanOn u Ω) {c : ℂ} {r : ℝ} (hr : 0 < r) (hB : closedBall c r ⊆ Ω) :
    ∃ v : ℂ → ℝ, Continuous v ∧ EqOn v u (ball c r)ᶜ ∧ v ≤ u ∧ SupermeanOn v Ω ∧
      ∀ a s, 0 < s → closedBall a s ⊆ ball c r → circleAverage v a s = v a := by
  obtain ⟨v,hv,hbd,hm⟩ := exists_disk_replacement hu c hr
  have hle : v ≤ u := by
    intro x
    by_cases hx : x ∈ ball c r
    · apply local_comparison_on_disk hu hv _ _ x hx
      · intro y hy
        apply le_of_eq (hbd _)
        exact fun h => (lt_irrefl r) (hy ▸ h)
      · intro y hy
        obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hy)
        exact ⟨s,hs,hsub,hsuper y s hs (hsub.trans (ball_subset_closedBall.trans hB)),hm y s hs hsub⟩
    · exact (hbd hx).le
  refine ⟨v,hv,hbd,hle,?_,hm⟩
  apply supermeanOn_of_local hv
  intro x hx δ hδ
  by_cases he : x ∈ ball c r
  · obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds he)
    let q := min s δ
    have hq : 0 < q := lt_min hs hδ
    exact ⟨q,hq,min_le_right ..,(hm x q hq ((closedBall_subset_closedBall (min_le_left ..)).trans hsub)).le⟩
  · obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
    let q := min s δ
    have hq : 0 < q := lt_min hs hδ
    refine ⟨q,hq,min_le_right ..,?_⟩
    rw [hbd he]
    exact (circleAverage_mono (hv.continuousOn.circleIntegrable hq.le) (hu.continuousOn.circleIntegrable hq.le)
      (fun y _ => hle y)).trans (hsuper x q hq ((closedBall_subset_closedBall (min_le_left ..)).trans hsub))

end ZeroEvolution
