/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactBranchLocalization
import ZeroEvolution.ObstacleContactRestriction
import ZeroEvolution.ContactFullSweep

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace ZeroEvolution

/-- The finite and polar contact comparisons for the polynomial
maximum give the charge bound in Theorem 1 under its harmonic-measure
singularity hypothesis. -/
theorem harmonic_contact_charge_le_sum (m u v μ : FiniteMeasure ℂ) (cM cA cB cP : ℝ)
    (hs : SingularToHarmonicMeasure (μ:Measure ℂ))
    (hMA : ∀ᵐ z : ℂ, normalizedPotential m z+cM = max (normalizedPotential u z+cA) (normalizedPotential v z+cB))
    (_hMPA : ∀ᵐ z : ℂ, normalizedPotential m z+cM = max (normalizedPotential u z+cA) (normalizedPotential μ z+cP))
    (_hMPB : ∀ᵐ z : ℂ, normalizedPotential m z+cM = max (normalizedPotential v z+cB) (normalizedPotential μ z+cP))
    (hdom : (m:Measure ℂ) ≤ (u:Measure ℂ)+(v:Measure ℂ)+(μ:Measure ℂ)) :
    (m:Measure ℂ) ≤ (u:Measure ℂ)+(v:Measure ℂ) := by
  have compact (ρ : FiniteMeasure ℂ) : CompactContactComparison m ρ μ := by
    intro K hK b c s hlm hlu he
    exact compact_contact_singular_error hK hlm hlu he
      (fun _ hη src => exists_compact_obstacle_sweep hK hη hs src)
  exact maximum_charge_of_compact_contacts m u v μ cM cA cB (compact u) (compact v) hMA hdom

end ZeroEvolution
