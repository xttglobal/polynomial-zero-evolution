/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HarmonicMeasure
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
open MeasureTheory Filter Metric Set Real InnerProductSpace
open scoped Topology BoundedContinuousFunction

namespace ZeroEvolution

/-- Bounded continuous tests with the circle mean property are reproduced by
ordinary harmonic measure. This version also applies to potentials whose mean
identity has been obtained by Fubini. -/
theorem IsHarmonicMeasure.integral_eq_of_circleMean {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (f : ℂ →ᵇ ℝ)
    (hf : ∀ c r, 0 < r → closedBall c r ⊆ Ω → circleAverage (f : ℂ → ℝ) c r = f c) :
    ∫ z, f z ∂(ω : Measure ℂ) = f a := by
  have hmaj (g : ℂ →ᵇ ℝ)
      (hg : ∀ c r, 0 < r → closedBall c r ⊆ Ω → circleAverage (g : ℂ → ℝ) c r = g c) :
      PerronMajorant Ω g g := by
    refine ⟨⟨-‖g‖,fun z _ => g.neg_norm_le_apply z⟩,g.continuous.continuousOn.lowerSemicontinuousOn,?_,?_⟩
    · intro c r hr hsub
      exact ⟨g.continuous.continuousOn.circleIntegrable hr.le,(hg c r hr hsub).le⟩
    · intro x _ d hd
      exact ((g.continuous.continuousWithinAt (s := Ω)).eventually (lt_mem_nhds hd)).mono fun _ h => h.le
  apply le_antisymm (hω.integral_le (hmaj f hf))
  have hn := hω.integral_le (hmaj (-f) (fun c r hr hsub => by
    change circleAverage (-(f : ℂ → ℝ)) c r = -(f c)
    rw [show -(f : ℂ → ℝ) = (-1:ℝ) • (f : ℂ → ℝ) by simp,circleAverage_smul,hf c r hr hsub]
    simp))
  change (∫ z, -(f z) ∂(ω : Measure ℂ)) ≤ -(f a) at hn
  rw [integral_neg,neg_le_neg_iff] at hn
  exact hn

/-- The Perron definition reproduces every bounded continuous harmonic test at
the pole, including for domains with irregular boundary. -/
theorem IsHarmonicMeasure.integral_eq_of_harmonic {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (f : ℂ →ᵇ ℝ) (hf : HarmonicOnNhd (f : ℂ → ℝ) Ω) :
    ∫ z, f z ∂(ω : Measure ℂ) = f a := by
  apply hω.integral_eq_of_circleMean
  intro c r hr hsub
  exact HarmonicOnNhd.circleAverage_eq (by simpa [abs_of_pos hr] using hf.mono hsub)

/-- The frontier of a component of an open subset of the plane lies in
the frontier of the open set. -/
theorem frontier_component_subset {D : Set ℂ} (hD : IsOpen D) (a : ℂ) :
    frontier (connectedComponentIn D a) ⊆ frontier D := by
  rw [hD.connectedComponentIn.frontier_eq,hD.frontier_eq]
  intro z hz
  refine ⟨closure_mono (connectedComponentIn_subset _ _) hz.1,?_⟩
  intro hzin
  have hz' := mem_connectedComponentIn hzin
  obtain ⟨q,hqz,hqa⟩ := _root_.mem_closure_iff.mp hz.1 _ hD.connectedComponentIn hz'
  have he := (connectedComponentIn_eq hqa).trans (connectedComponentIn_eq hqz).symm
  apply hz.2
  rwa [he]

/-- Sweeping from the component of a disk with a compact obstacle puts
mass only on the obstacle and the outer circle. -/
theorem IsHarmonicMeasure.support_compact_obstacle {w a : ℂ} {R : ℝ} {K : Set ℂ}
    (hK : IsCompact K) {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure (connectedComponentIn (ball w R \ K) a) a ω) :
    (ω : Measure ℂ) (K ∪ sphere w R)ᶜ = 0 := by
  apply measure_mono_null _ hω.supported
  apply compl_subset_compl.mpr
  intro z hz
  have h := frontier_component_subset (isOpen_ball.sdiff hK.isClosed) a hz
  change z ∈ frontier (ball w R ∩ Kᶜ) at h
  rcases frontier_inter_subset _ _ h with he | he
  · exact Or.inr (frontier_ball_subset_sphere he.1)
  · have hb := he.2
    rw [frontier_compl] at hb
    exact Or.inl (hK.isClosed.frontier_subset hb)

/-- Harmonic tests vanishing at the outer circle see just the part swept onto
the compact obstacle. -/
theorem IsHarmonicMeasure.integral_compact_obstacle {w a : ℂ} {R : ℝ} {K : Set ℂ}
    (hK : IsCompact K) {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure (connectedComponentIn (ball w R \ K) a) a ω)
    (f : ℂ →ᵇ ℝ) (hf : HarmonicOnNhd (f : ℂ → ℝ) (ball w R \ K))
    (hzero : ∀ z ∈ sphere w R, f z = 0) :
    ∫ z in K, f z ∂(ω : Measure ℂ) = f a := by
  rw [← integral_indicator hK.measurableSet,← hω.integral_eq_of_harmonic f (hf.mono (connectedComponentIn_subset _ _))]
  apply integral_congr_ae
  have hs : ∀ᵐ z ∂(ω : Measure ℂ), z ∈ K ∪ sphere w R := hω.support_compact_obstacle hK
  filter_upwards [hs] with z hz
  by_cases hk : z ∈ K
  · exact indicator_of_mem hk _
  · rw [indicator_of_notMem hk,hzero z (hz.resolve_left hk)]

end ZeroEvolution
