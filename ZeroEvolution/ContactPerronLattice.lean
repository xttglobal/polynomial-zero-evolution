/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPerronFunctional
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
open Filter Set Real Metric MeasureTheory InnerProductSpace
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

private theorem supermean_zero (Ω : Set ℂ) : SupermeanOn (fun _ => (0:ℝ)) Ω :=
  fun c r _ _ => (circleAverage_const ..).le

private theorem supermean_add {Ω : Set ℂ} {f g : ℂ →ᵇ ℝ}
    (hf : SupermeanOn (f : ℂ → ℝ) Ω) (hg : SupermeanOn (g : ℂ → ℝ) Ω) :
    SupermeanOn ((f+g : ℂ →ᵇ ℝ) : ℂ → ℝ) Ω := by
  intro c r hr hB
  change circleAverage (fun z => f z+g z) c r ≤ f c+g c
  rw [circleAverage_fun_add (f.continuous.continuousOn.circleIntegrable hr.le)
    (g.continuous.continuousOn.circleIntegrable hr.le)]
  exact add_le_add (hf c r hr hB) (hg c r hr hB)

private theorem supermean_min {Ω : Set ℂ} {f g : ℂ →ᵇ ℝ}
    (hf : SupermeanOn (f : ℂ → ℝ) Ω) (hg : SupermeanOn (g : ℂ → ℝ) Ω) :
    SupermeanOn ((f ⊓ g : ℂ →ᵇ ℝ) : ℂ → ℝ) Ω := by
  intro c r hr hB
  apply le_min
  · exact (circleAverage_mono ((f⊓g).continuous.continuousOn.circleIntegrable hr.le)
      (f.continuous.continuousOn.circleIntegrable hr.le) (fun x _ => min_le_left ..)).trans (hf c r hr hB)
  · exact (circleAverage_mono ((f⊓g).continuous.continuousOn.circleIntegrable hr.le)
      (g.continuous.continuousOn.circleIntegrable hr.le) (fun x _ => min_le_right ..)).trans (hg c r hr hB)

private def traces (Ω : Set ℂ) : Set C(closure Ω,ℝ) := {g | ∃ A B : ℂ →ᵇ ℝ,
  SupermeanOn (A : ℂ → ℝ) Ω ∧ SupermeanOn (B : ℂ → ℝ) Ω ∧ ∀ z, g z = A z-B z}

private theorem traces_neg {Ω : Set ℂ} {u : C(closure Ω,ℝ)} (hu : u ∈ traces Ω) : -u ∈ traces Ω := by
  obtain ⟨A,B,hA,hB,h⟩ := hu
  exact ⟨B,A,hB,hA,fun z => by change -u z = _; rw [h]; ring⟩

private theorem traces_inf {Ω : Set ℂ} {u v : C(closure Ω,ℝ)} (hu : u ∈ traces Ω) (hv : v ∈ traces Ω) :
    u ⊓ v ∈ traces Ω := by
  obtain ⟨A,B,hA,hB,hu⟩ := hu
  obtain ⟨C,D,hC,hD,hv⟩ := hv
  refine ⟨(A+D)⊓(C+B),B+D,supermean_min (supermean_add hA hD) (supermean_add hC hB),
    supermean_add hB hD,fun z => ?_⟩
  change min (u z) (v z) = min (A z+D z) (C z+B z) - (B z+D z)
  rw [hu,hv]
  rcases le_total (A z+D z) (C z+B z) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith : A z-B z ≤ C z-D z)]; ring
  · rw [min_eq_right h,min_eq_right (by linarith : C z-D z ≤ A z-B z)]; ring

private theorem clipped_harmonic {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) {H : ℂ → ℝ}
    (hH : HarmonicOnNhd H univ) : ∃ f : ℂ →ᵇ ℝ, SupermeanOn (f : ℂ → ℝ) Ω ∧ EqOn f H (closure Ω) := by
  have hc := continuousOn_univ.mp hH.continuousOn
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  let C := |M|
  let f : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => max (-C) (min C (H z)))
    (continuous_const.max (continuous_const.min hc)) C (fun z => by
      rw [Real.norm_eq_abs,abs_le]; exact ⟨le_max_left ..,max_le (neg_le_self (abs_nonneg _)) (min_le_left ..)⟩)
  have he : EqOn f H (closure Ω) := by
    intro z hz
    have h := (hM z hz).trans (le_abs_self M)
    rw [Real.norm_eq_abs,abs_le] at h
    change max (-C) (min C (H z)) = H z
    rw [min_eq_right h.2,max_eq_right h.1]
  refine ⟨f,fun c r hr hB => ?_,he⟩
  rw [circleAverage_congr_sphere (f₂ := H) (fun z hz => he (subset_closure (hB (sphere_subset_closedBall
      (by simpa [abs_of_pos hr] using hz))))),HarmonicOnNhd.circleAverage_eq (hH.mono (subset_univ _)),
    he (subset_closure (hB (mem_closedBall_self hr.le)))]

private theorem traces_dense {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) : closure (traces Ω) = ⊤ := by
  letI : CompactSpace (closure Ω : Set ℂ) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hnon : (traces Ω).Nonempty := by
    refine ⟨0,?_⟩
    exact ⟨0,0,supermean_zero Ω,supermean_zero Ω,fun _ => by simp⟩
  have hsup (u : C(closure Ω,ℝ)) (hu : u ∈ traces Ω) (v : C(closure Ω,ℝ)) (hv : v ∈ traces Ω) : u ⊔ v ∈ traces Ω := by
    have he : -(-u ⊓ -v) = u ⊔ v := by
      ext z; change -min (-u z) (-v z) = max (u z) (v z)
      rcases le_total (u z) (v z) with h|h
      · rw [max_eq_right h,min_eq_right (neg_le_neg h),neg_neg]
      · rw [max_eq_left h,min_eq_left (neg_le_neg h),neg_neg]
    exact he ▸ traces_neg (traces_inf (traces_neg hu) (traces_neg hv))
  apply ContinuousMap.sublattice_closure_eq_top (traces Ω) hnon (fun _ hu _ hv => traces_inf hu hv) hsup
  intro v x y
  let F (z : ℂ) : ℂ := (v x:ℝ) + ((v y-v x:ℝ):ℂ) * ((z-(x:ℂ))/((y:ℂ)-(x:ℂ)))
  let H (z : ℂ) := (F z).re
  have hH : HarmonicOnNhd H univ := fun z _ => (show AnalyticAt ℂ F z by dsimp [F]; fun_prop).harmonicAt_re
  obtain ⟨A,hA,he⟩ := clipped_harmonic hb hH
  let g : C(closure Ω,ℝ) := ⟨fun z => A z,A.continuous.comp continuous_subtype_val⟩
  refine ⟨g,?_,?_,?_⟩
  · exact ⟨A,0,hA,supermean_zero Ω,fun z => (sub_zero (A z)).symm⟩
  · change A x = _; rw [he x.2]; simp [H,F]
  · change A y = _; rw [he y.2]
    by_cases hxy : x=y
    · simp [hxy,H,F]
    · have hn : (y:ℂ)-(x:ℂ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne (Ne.symm hxy))
      simp [H,F,div_self hn]

/-- On a bounded planar set, differences of bounded continuous supermean
functions approximate every continuous boundary datum uniformly. The lattice
argument uses affine harmonic tests to interpolate each prescribed pair. -/
theorem exists_supermean_difference_approximation {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (f : ℂ →ᵇ ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ A B : ℂ →ᵇ ℝ, SupermeanOn (A : ℂ → ℝ) Ω ∧ SupermeanOn (B : ℂ → ℝ) Ω ∧
      ∀ z ∈ closure Ω, |f z-(A z-B z)| < ε := by
  letI : CompactSpace (closure Ω : Set ℂ) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let g : C(closure Ω,ℝ) := ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩
  have hg : g ∈ closure (traces Ω) := by rw [traces_dense hb]; trivial
  obtain ⟨h,⟨A,B,hA,hB,hh⟩,hclose⟩ := Metric.mem_closure_iff.mp hg ε he
  refine ⟨A,B,hA,hB,fun z hz => ?_⟩
  have h₁ := (ContinuousMap.dist_apply_le_dist (f := g) (g := h) ⟨z,hz⟩).trans_lt hclose
  change dist (f z) (h ⟨z,hz⟩) < ε at h₁
  rwa [Real.dist_eq,hh] at h₁

end ZeroEvolution
