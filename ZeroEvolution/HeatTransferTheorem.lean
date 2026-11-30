/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferLaw
import ZeroEvolution.PreparationExistence

noncomputable section
open Filter MeasureTheory Polynomial
open scoped Topology
namespace ZeroEvolution

theorem deterministic_heat_measure_of_derivative_barrier (H : DerivativeBarrierLowerAtNonatoms)
    (μ : FiniteMeasure ℂ) (hm : μ.mass=1) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    (τ : ℂ) : ∃ η : FiniteMeasure ℂ, η.mass=1 ∧
      ∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n τ (Q n))) atTop (𝓝 η) := by
  obtain ⟨P,hP⟩ := exists_preparation μ hm
  exact deterministic_heat_law_of_derivative_barrier H hP hs τ

end ZeroEvolution
