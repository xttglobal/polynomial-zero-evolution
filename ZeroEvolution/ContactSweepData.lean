/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CompactLogFarField
import ZeroEvolution.HarmonicMeasure

noncomputable section
open MeasureTheory Set
namespace ZeroEvolution

/-- A probability supported by the obstacle whose logarithmic potential is
finite and continuous everywhere. Differences of such potentials are
bounded and have zero limit at infinity. -/
structure IsObstacleProbe (K : Set ℂ) (η : FiniteMeasure ℂ) : Prop where
  mass : η.mass = 1
  supported : ∀ᵐ z ∂(η : Measure ℂ), z ∈ K
  continuous_potential : ∃ U : ℂ → ℝ, Continuous U ∧ ∀ z, canonicalPotential η z = (U z:EReal)

/-- Full-plane sweeping of a finite source onto a compact obstacle. The
part from poles outside the obstacle is singular to the initial input and
has no mass on any logarithmic pole locus. -/
structure IsCompactObstacleSweep (K : Set ℂ) (input src τ : FiniteMeasure ℂ) : Prop where
  mass : τ.mass = src.mass
  supported : ∀ᵐ z ∂(τ : Measure ℂ), z ∈ K
  outside : ∃ σ : Measure ℂ, (τ : Measure ℂ) = (src : Measure ℂ).restrict K+σ ∧ (input : Measure ℂ) ⟂ₘ σ ∧
    ∀ ρ : FiniteMeasure ℂ, σ {z | canonicalPotential ρ z = ⊥} = 0
  moments : ∀ η ξ : FiniteMeasure ℂ, IsObstacleProbe K η → IsObstacleProbe K ξ →
    (∫ z, ordinaryLogPotential η z-ordinaryLogPotential ξ z ∂(τ : Measure ℂ)) =
      ∫ z, ordinaryLogPotential η z-ordinaryLogPotential ξ z ∂(src : Measure ℂ)

end ZeroEvolution
