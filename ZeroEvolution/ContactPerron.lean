/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HarmonicMeasure
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section
open Classical Filter Set Real Metric MeasureTheory InnerProductSpace
open scoped Topology BoundedContinuousFunction InnerProductSpace

namespace ZeroEvolution

/-- The negative part clipped to zero outside the domain is lower
semicontinuous whenever the lower boundary limits are nonnegative. -/
private theorem clipped_lower {Ω : Set ℂ} (ho : IsOpen Ω) {u : ℂ → ℝ}
    (hu : LowerSemicontinuousOn u Ω)
    (hf : ∀ x ∈ frontier Ω, ∀ d < 0, ∀ᶠ z in 𝓝[Ω] x, d ≤ u z) :
    LowerSemicontinuous (fun z => if z ∈ Ω then min (u z) 0 else 0) := by
  classical
  intro x d hd
  by_cases hx : x ∈ Ω
  · simp only [if_pos hx,lt_min_iff] at hd
    have hh := hu x hx d hd.1
    rw [ho.nhdsWithin_eq hx] at hh
    filter_upwards [hh,ho.mem_nhds hx] with z hz hz'
    simp [hz',lt_min_iff,hz,hd.2]
  · simp only [if_neg hx] at hd
    by_cases hc : x ∈ closure Ω
    · have hb : x ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hc,hx⟩
      obtain ⟨e,hde,he⟩ := exists_between hd
      have hh := eventually_nhdsWithin_iff.mp (hf x hb e he)
      filter_upwards [hh] with z hz
      split_ifs with hzin
      · exact lt_min (hde.trans_le (hz hzin)) hd
      · exact hd
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with z hz
      simp [show z ∉ Ω from fun he => hz (subset_closure he),hd]

/-- Minimum principle for the upper Perron class on an arbitrary bounded open
set. A negative value forces an interior minimum after a small negative
quadratic perturbation. The affine harmonic comparison on a circle at that
minimum gains exactly the perturbation times the squared radius. -/
theorem local_supermean_nonneg {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℂ → ℝ} (hu : LowerSemicontinuousOn u Ω)
    (hf : ∀ x ∈ frontier Ω, ∀ d < 0, ∀ᶠ z in 𝓝[Ω] x, d ≤ u z)
    (hloc : ∀ x ∈ Ω, ∃ r > 0, closedBall x r ⊆ Ω ∧ CircleIntegrable u x r ∧ circleAverage u x r ≤ u x)
    {a : ℂ} (ha : a ∈ Ω) : 0 ≤ u a := by
  classical
  by_contra! hneg
  let v (z : ℂ) := if z ∈ Ω then min (u z) 0 else 0
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0:ℂ)).mp hb.closure
  have hn (z : ℂ) (hz : z ∈ closure Ω) : ‖z‖ ≤ R := by
    simpa [mem_closedBall] using hR hz
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hn a (subset_closure ha))
  let ε := -u a/(2*(R^2+1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
  have hid : ε*(2*(R^2+1)) = -u a := div_mul_cancel₀ _ (by positivity)
  let g (z : ℂ) := v z + -(ε*‖z‖^2)
  have hg : LowerSemicontinuous g :=
    (clipped_lower ho hu hf).add (show Continuous (fun z : ℂ => -(ε*‖z‖^2)) by fun_prop).lowerSemicontinuous
  obtain ⟨x,hx,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨a,subset_closure ha⟩ hb.isCompact_closure
    (hg.lowerSemicontinuousOn _ : LowerSemicontinuousOn _ (closure Ω))
  have hxv : v x < 0 := by
    have hm := hmin (subset_closure ha)
    change v x + -(ε*‖x‖^2) ≤ v a + -(ε*‖a‖^2) at hm
    rw [show v a = u a by simp [v,ha,min_eq_left hneg.le]] at hm
    nlinarith [mul_nonneg hε.le (sq_nonneg ‖a‖),
      mul_nonneg hε.le (sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg x]) (hn x hx)))]
  have hxin : x ∈ Ω := by by_contra hn; simp [v,hn] at hxv
  have hux : u x < 0 := by simpa [v,hxin] using hxv
  have hveq : v x = u x := by simp [v,hxin,min_eq_left hux.le]
  obtain ⟨r,hr,hrB,hi,hm⟩ := hloc x hxin
  let C := u x - ε*‖x‖^2
  let H (z : ℂ) := C+ε*(2*⟪x,z⟫_ℝ +r^2-‖x‖^2)
  have hh : HarmonicOnNhd H univ := by
    intro z _
    have hi := (show AnalyticAt ℂ (fun y : ℂ => y) z by fun_prop).harmonicAt.comp_CLM (innerSL ℝ x)
    change HarmonicAt (fun y : ℂ => ⟪x,y⟫_ℝ) z at hi
    exact (harmonicAt_const C).add (((hi.const_smul (c := (2:ℝ))).add (harmonicAt_const (r^2))
      |>.sub (harmonicAt_const (‖x‖^2))).const_smul (c := ε))
  have hle (z : ℂ) (hz : z ∈ sphere x |r|) : H z ≤ u z := by
    rw [abs_of_pos hr] at hz
    have hzin := hrB (sphere_subset_closedBall hz)
    have hm := hmin (subset_closure hzin)
    change v x + -(ε*‖x‖^2) ≤ v z + -(ε*‖z‖^2) at hm
    rw [hveq,show v z = min (u z) 0 by simp [v,hzin]] at hm
    have hnorm := norm_sub_sq_real z x
    rw [← dist_eq_norm,show dist z x = r from hz,real_inner_comm x z] at hnorm
    dsimp only [H,C]
    nlinarith only [hm,min_le_left (u z) 0,congrArg (ε * ·) hnorm]
  have hle' := (circleAverage_mono ((hh.continuousOn.mono (subset_univ _)).circleIntegrable hr.le) hi hle).trans hm
  rw [HarmonicOnNhd.circleAverage_eq (hh.mono (subset_univ _))] at hle'
  dsimp only [H,C] at hle'
  rw [real_inner_self_eq_norm_mul_norm] at hle'
  nlinarith [mul_pos hε (sq_pos_of_pos hr)]

/-- Ordinary upper Perron functions with nonnegative boundary data are nonnegative. -/
theorem PerronMajorant.nonneg {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : ℂ →ᵇ ℝ} {u : ℂ → ℝ} (hu : PerronMajorant Ω f u)
    (hf : ∀ x ∈ frontier Ω, 0 ≤ f x) {a : ℂ} (ha : a ∈ Ω) : 0 ≤ u a := by
  apply local_supermean_nonneg ho hb hu.lsc (fun x hx d hd => hu.boundary x hx d (hd.trans_le (hf x hx))) _ ha
  intro x hx
  obtain ⟨r,hr,hB⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  exact ⟨r,hr,hB,hu.mean x r hr hB⟩

end ZeroEvolution
