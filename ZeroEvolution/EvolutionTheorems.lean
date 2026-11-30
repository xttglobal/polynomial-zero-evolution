/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactTaylorTheorem
import ZeroEvolution.DerivativeLaw
import ZeroEvolution.HeatTransferTheorem
import ZeroEvolution.CompactOutput

noncomputable section
open Set Filter MeasureTheory Polynomial Real Complex InnerProductSpace
open scoped Topology Laplacian NNReal
namespace ZeroEvolution

/-- Theorem 1, differentiation. If `μ` is singular to boundary harmonic measure and
`0 ≤ t < 1`, then for every preparation `P N` of `μ` and every order `k N ≤ N` with
`k N / N → t`, the zero measures of `D_{k N} (P N)` converge weakly to the Riesz measure `η`
of the barrier `B_t`, of mass `1 - t`, and the log modulus per degree tends to `B_t` in local `L¹`. -/
theorem deterministic_derivative_law
    (μ : FiniteMeasure ℂ) (hm : μ.mass=1) (hs : SingularToHarmonicMeasure (μ:Measure ℂ))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    ∃ η : FiniteMeasure ℂ, (η.mass:ℝ)=1-t ∧
      (∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ z : ℂ, (derivativeBarrier μ z t).toReal*(Δ ψ) z) = 2*Real.pi*∫ z, ψ z ∂(η:Measure ℂ)) ∧
      ∀ (P : ℕ → ℂ[X]), Prepares P μ → ∀ k : ℕ → ℕ, (∀ n, k n ≤ n) →
        Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t) →
        Tendsto (fun n => zeroMeasure n (macDerivative (k n) (P n))) atTop (𝓝 η) ∧
        ∀ R ≥ 0, Tendsto (fun n => ∫ z in Metric.closedBall (0:ℂ) R,
          |inputNormalizedLog n (P n) (macDerivative (k n) (P n)) z - (derivativeBarrier μ z t).toReal|) atTop (𝓝 0) :=
  deterministic_derivative_law_of_barrier derivative_barrier_lower_at_nonatoms μ hm hs ht₀ ht₁

/-- Theorem 1, sublinear order: if `k N / N → 0`, the derivative zero measures tend to `μ`. -/
theorem Prepares.sublinear_derivative_limit
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ:Measure ℂ))
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => zeroMeasure n (macDerivative (k n) (P n))) atTop (𝓝 μ) :=
  Prepares.sublinear_derivative_law derivative_barrier_lower_at_nonatoms hp hs hk ht

/-- Theorem 1, heat flow. If `μ` is singular to boundary harmonic measure, then at each fixed
`τ ∈ ℂ` the zero measures of `E_N(τ) P_N` converge weakly to one probability `η`, the same for
every preparation `P_N` of `μ`. -/
theorem deterministic_heat_law
    (μ : FiniteMeasure ℂ) (hm : μ.mass=1) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    (τ : ℂ) : ∃ η : FiniteMeasure ℂ, η.mass=1 ∧
      ∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n τ (Q n))) atTop (𝓝 η) :=
  deterministic_heat_measure_of_derivative_barrier derivative_barrier_lower_at_nonatoms μ hm hs τ

/-- Theorem 1, heat barrier: at `τ = -c² r` with `‖c‖ = 1` and `r > 0`, the heat law is the
rotation by `c` of the Riesz measure of the barrier `W_r` of the input rotated by `c⁻¹`. -/
theorem heat_riesz_law_at_rotation
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    {c : ℂ} (hc₁ : ‖c‖=1) {r : ℝ} (hr : 0 < r) : ∃ η : FiniteMeasure ℂ, η.mass=1 ∧
      (∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ z : ℂ, (heatBarrier (μ.map (c⁻¹*·)) z r).toReal*(Δ ψ) z) =
          2*Real.pi*∫ z, ψ z ∂(η:Measure ℂ)) ∧
      ∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n (c^2*(-(r:ℂ))) (Q n))) atTop (𝓝 (η.map (c*·))) :=
  heat_riesz_law_at_rotation_of_derivative_barrier derivative_barrier_lower_at_nonatoms hp hs hc₁ hr

/-- Theorem 1, heat barrier at every nonzero `τ`: write `τ = -c² ‖τ‖` with `‖c‖ = 1`; the heat
law is the rotation by `c` of the Riesz measure of `W_{‖τ‖}` for the input rotated by `c⁻¹`. -/
theorem rotated_heat_riesz_law
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    {τ : ℂ} (hτ : τ ≠ 0) : ∃ (c : ℂ) (η : FiniteMeasure ℂ), ‖c‖=1 ∧ c^2*(-(‖τ‖:ℂ))=τ ∧ η.mass=1 ∧
      (∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ z : ℂ, (heatBarrier (μ.map (c⁻¹*·)) z ‖τ‖).toReal*(Δ ψ) z) =
          2*Real.pi*∫ z, ψ z ∂(η:Measure ℂ)) ∧
      ∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n τ (Q n))) atTop (𝓝 (η.map (c*·))) :=
  rotated_heat_riesz_law_of_derivative_barrier derivative_barrier_lower_at_nonatoms hp hs hτ

/-- Compact input controls the limiting heat support even for preparations
with outlying individual zeros. -/
theorem compact_heat_law (μ : FiniteMeasure ℂ) (hm : μ.mass=1)
    (hs : SingularToHarmonicMeasure (μ:Measure ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ᵐ w ∂(μ:Measure ℂ), ‖w‖ ≤ R) (τ : ℂ) :
    ∃ η : FiniteMeasure ℂ, η.mass=1 ∧ (∀ᵐ w ∂(η:Measure ℂ), ‖w‖ ≤ R+2*Real.sqrt ‖τ‖) ∧
      ∀ P : ℕ → ℂ[X], Prepares P μ → Tendsto (fun n => zeroMeasure n (heat n τ (P n))) atTop (𝓝 η) := by
  obtain ⟨P,hP⟩ := exists_preparation μ hm
  obtain ⟨η,hm',hη⟩ := deterministic_heat_law μ hm hs τ
  exact ⟨η,hm',hP.compact_heat_output hR hD τ hη,hη⟩

/-- Compact input controls the limiting derivative support: if `μ` is supported in `‖z‖ ≤ R`,
so is the derivative law at every fraction `0 ≤ t < 1`. -/
theorem compact_derivative_law (μ : FiniteMeasure ℂ) (hm : μ.mass=1)
    (hs : SingularToHarmonicMeasure (μ:Measure ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ᵐ w ∂(μ:Measure ℂ), ‖w‖ ≤ R) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t)) :
    ∃ η : FiniteMeasure ℂ, (η.mass:ℝ)=1-t ∧ (∀ᵐ w ∂(η:Measure ℂ), ‖w‖ ≤ R) ∧
      ∀ P : ℕ → ℂ[X], Prepares P μ →
        Tendsto (fun n => zeroMeasure n (macDerivative (k n) (P n))) atTop (𝓝 η) := by
  obtain ⟨P,hP⟩ := exists_preparation μ hm
  obtain ⟨η,hm',_,hη⟩ := deterministic_derivative_law μ hm hs ht₀ ht₁
  have hw (Q : ℕ → ℂ[X]) (hQ : Prepares Q μ) := (hη Q hQ k hk ht).1
  exact ⟨η,hm',hP.compact_derivative_output hR hD k hw,hw⟩

end ZeroEvolution
