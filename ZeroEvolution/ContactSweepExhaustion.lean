/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactBalayage
import ZeroEvolution.ContactPerron
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology BoundedContinuousFunction ENNReal
namespace ZeroEvolution

/-- Comparing Perron majorants in nested open sets. The smaller boundary data
must vanish or be nonpositive on any boundary not inherited from the larger
set. This covers compact obstacles in growing disks. -/
theorem harmonicMeasure_mono_of_shared_boundary {D E : Set ℂ} (hE : IsOpen E) (hb : Bornology.IsBounded E)
    (hDE : D ⊆ E) {a : ℂ} {σ τ : ProbabilityMeasure ℂ} (hσ : IsHarmonicMeasure D a σ)
    (hτ : IsHarmonicMeasure E a τ) (f : ℂ →ᵇ ℝ) (hn : ∀ x ∈ frontier E, 0 ≤ f x)
    (hbd : ∀ x ∈ frontier D, x ∈ frontier E ∨ f x ≤ 0) :
    (∫ x, f x ∂(σ:Measure ℂ)) ≤ ∫ x, f x ∂(τ:Measure ℂ) := by
  apply EReal.coe_le_coe_iff.mp
  rw [hτ.perron]; apply le_iInf; intro u
  apply EReal.coe_le_coe_iff.mpr (hσ.integral_le ⟨?_,?_,?_,?_⟩)
  · obtain ⟨B,hB⟩ := u.property.lower
    exact ⟨B,fun z hz => hB z (hDE hz)⟩
  · intro x hx d hd
    exact (u.property.lsc x (hDE hx) d hd).filter_mono (nhdsWithin_mono _ hDE)
  · intro x r hr hR; exact u.property.mean x r hr (hR.trans hDE)
  · intro x hx d hd
    rcases hbd x hx with he|hf
    · exact (u.property.boundary x he d hd).filter_mono (nhdsWithin_mono _ hDE)
    · filter_upwards [self_mem_nhdsWithin (a := x) (s := D)] with y hy
      exact (hd.le.trans hf).trans (u.property.nonneg hE hb hn (hDE hy))

/-- Compact-obstacle tests supported away from the inner outer-circle gain
harmonic measure when the outer circle is moved farther away. -/
theorem harmonicMeasure_nested_obstacle {b a : ℂ} {r R : ℝ} {K : Set ℂ} (hK : IsCompact K) (hr : r ≤ R)
    {σ τ : ProbabilityMeasure ℂ}
    (hσ : IsHarmonicMeasure (connectedComponentIn (ball b r \ K) a) a σ)
    (hτ : IsHarmonicMeasure (connectedComponentIn (ball b R \ K) a) a τ)
    (f : ℂ →ᵇ ℝ) (hn : ∀ z, 0 ≤ f z) (hz : ∀ z ∈ sphere b r, f z = 0) :
    (∫ z, f z ∂(σ:Measure ℂ)) ≤ ∫ z, f z ∂(τ:Measure ℂ) := by
  let D := connectedComponentIn (ball b r \ K) a
  let E := connectedComponentIn (ball b R \ K) a
  have ho : IsOpen E := (isOpen_ball.sdiff hK.isClosed).connectedComponentIn
  have hB : Bornology.IsBounded E := isBounded_ball.subset ((connectedComponentIn_subset _ _).trans sdiff_subset)
  have hDE : D ⊆ E := connectedComponentIn_mono _ (sdiff_subset_sdiff_left (ball_subset_ball hr))
  apply harmonicMeasure_mono_of_shared_boundary ho hB hDE hσ hτ f (fun x _ => hn x)
  intro x hx
  have hs := frontier_component_subset (isOpen_ball.sdiff hK.isClosed) a hx
  rcases frontier_inter_subset (ball b r) Kᶜ hs with hs|hs
  · exact Or.inr (hz x (frontier_ball_subset_sphere hs.1)).le
  · apply Or.inl
    rw [ho.frontier_eq]
    refine ⟨closure_mono hDE (frontier_subset_closure hx),?_⟩
    intro he
    have hnot := (connectedComponentIn_subset _ _ he).2
    have hkf : x ∈ frontier K := by simpa only [frontier_compl] using hs.2
    exact hnot (hK.isClosed.frontier_subset hkf)

/-- A bounded harmonic test which is bounded below on the obstacle and large
on the enclosing circle controls the probability of escaping from the disk
before the obstacle is reached. -/
theorem harmonicMeasure_outer_mass_bound {b a : ℂ} {R A M : ℝ} {K : Set ℂ} (hK : IsCompact K)
    {ω : ProbabilityMeasure ℂ} (hω : IsHarmonicMeasure (connectedComponentIn (ball b R \ K) a) a ω)
    (f : ℂ →ᵇ ℝ) (hf : ∀ c r, 0 < r → closedBall c r ⊆ ball b R \ K → circleAverage (f : ℂ → ℝ) c r = f c)
    (hA : ∀ z ∈ K, A ≤ f z) (hc : ∀ z ∈ sphere b R, A+M ≤ f z) (hM : 0 ≤ M) :
    (ω : Measure ℂ).real (sphere b R)*M ≤ f a-A := by
  have hi : Integrable ((sphere b R).indicator (fun _ : ℂ => M)) (ω:Measure ℂ) :=
    (integrable_const M).indicator isClosed_sphere.measurableSet
  have hsup : ∀ᵐ z ∂(ω:Measure ℂ), z ∈ K ∪ sphere b R := hω.support_compact_obstacle hK
  have hh := integral_mono_ae ((integrable_const A).add hi) (f.integrable (ω:Measure ℂ)) (hsup.mono fun z hz => by
    change A+(sphere b R).indicator (fun _ => M) z ≤ f z
    by_cases h : z ∈ sphere b R
    · rw [indicator_of_mem h]; exact hc z h
    · rw [indicator_of_notMem h,add_zero]; exact hA z (hz.resolve_right h))
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) hi,integral_const,integral_indicator_const _ isClosed_sphere.measurableSet,
    measureReal_univ_eq_one,one_smul,smul_eq_mul,hω.integral_eq_of_circleMean f
      (fun c r hr hR => hf c r hr (hR.trans (connectedComponentIn_subset _ _)))] at hh
  linarith

end ZeroEvolution
