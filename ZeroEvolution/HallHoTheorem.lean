/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactTaylorTheorem
import ZeroEvolution.HallHoOutput

noncomputable section
open Set Filter MeasureTheory Polynomial Real Complex InnerProductSpace
open scoped Topology Laplacian NNReal
namespace ZeroEvolution

/-- The characteristic law of §5 (additive Hall–Ho conjecture). Let `μ` be a compactly supported
probability whose Cauchy transform `m` is `L`-Lipschitz. At each `τ ∈ ℂ` every preparation of
`μ` has the same heat law `ν τ`. For `‖τ‖ L < 1`, `ν τ` is the push-forward of `μ` under
`p ↦ p - τ m(p)`, its ordinary potential satisfies the characteristic formula, its gradient is
`m` at the inverse label and is `L / (1 - ‖τ‖ L)`-Lipschitz, and the doubled potential
`S = 2 V_τ` satisfies `∂_τ S = (∂_z S)² / 2`. -/
theorem hallHo_characteristic_law
    (μ : FiniteMeasure ℂ) (hmass : μ.mass = 1) {L : ℝ≥0} (hm : LipschitzWith L (inputCauchyTransform μ))
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ᵐ z ∂(μ:Measure ℂ), ‖z‖ ≤ R) :
    ∃ ν : ℂ → FiniteMeasure ℂ,
      (∀ τ, (ν τ).mass = 1 ∧ ∀ P : ℕ → ℂ[X], Prepares P μ →
        Tendsto (fun n => zeroMeasure n (heat n τ (P n))) atTop (𝓝 (ν τ))) ∧
      (∀ τ, ‖τ‖*L < 1 → ν τ = μ.map (characteristic (inputCauchyTransform μ) τ) ∧
        (∀ p, ordinaryLogPotential (ν τ) (characteristic (inputCauchyTransform μ) τ p) =
          ordinaryLogPotential μ p - (τ*(inputCauchyTransform μ p)^2).re/2) ∧
        (∀ w, HasFDerivAt (ordinaryLogPotential (ν τ))
          (realDifferential (inputCauchyTransform μ (inputLabel (inputCauchyTransform μ) τ w))) w) ∧
        LipschitzWith (L/(1-‖τ‖₊*L)) (fun w => inputCauchyTransform μ (inputLabel (inputCauchyTransform μ) τ w))) ∧
      (∀ x : ℂ × ℂ, ‖x.1‖*L < 1 →
        let D := fderiv ℝ (fun y : ℂ × ℂ => 2*ordinaryLogPotential (ν y.1) y.2) x
        wirtingerComponent D (1,0) (I,0) = (wirtingerComponent D (0,1) (0,I))^2/2) :=
  hallHo_output_of_derivative_barrier derivative_barrier_lower_at_nonatoms μ hmass hm hR hs

end ZeroEvolution
