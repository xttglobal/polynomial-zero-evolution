/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.PotentialFubini
import ZeroEvolution.LogKernel
import ZeroEvolution.PolynomialPotential

noncomputable section
open MeasureTheory Filter Set Polynomial
open scoped Topology

namespace ZeroEvolution

/-- The normalized potential from §2, with the Lebesgue integral giving an a.e. representative. -/
def normalizedPotential (ν : FiniteMeasure ℂ) (z : ℂ) : ℝ :=
  ∫ b, Real.log ‖z-b‖ - Real.log (max 1 ‖b‖) ∂(ν : Measure ℂ)

theorem three_potential_errors (ν μ : FiniteMeasure ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (R : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) R, |normalizedPotential ν z - normalizedPotential μ z|) ≤
      (∫ z in Metric.closedBall (0 : ℂ) R, ‖(∫ b, truncatedLogKernel δ z b ∂(ν : Measure ℂ)) -
        ∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ)‖) +
      (Real.pi * δ^2 / 2) * ((ν.mass : ℝ) + (μ.mass : ℝ)) := by
  let D := Metric.closedBall (0 : ℂ) R
  let P (η : FiniteMeasure ℂ) (z : ℂ) := ∫ b, truncatedLogKernel δ z b ∂(η : Measure ℂ)
  let E (η : FiniteMeasure ℂ) (z : ℂ) := |P η z - normalizedPotential η z|
  have e₁ := truncated_potential_error (ν : Measure ℂ) hδ hδ₁ D
  have e₂ := truncated_potential_error (μ : Measure ℂ) hδ hδ₁ D
  change IntegrableOn (E ν) D ∧ (∫ z in D, E ν z) ≤ _ at e₁
  change IntegrableOn (E μ) D ∧ (∫ z in D, E μ z) ≤ _ at e₂
  have hmid : IntegrableOn (fun z => ‖P ν z - P μ z‖) D :=
    ((truncated_potential_integrableOn hδ hδ₁ ν).sub (truncated_potential_integrableOn hδ hδ₁ μ)).norm
  calc
    _ ≤ ∫ z in D, (E ν z + ‖P ν z - P μ z‖) + E μ z := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _))
        ((e₁.1.add hmid).add e₂.1)
      apply ae_of_all
      intro z
      have h := abs_sub_le (normalizedPotential ν z) (P ν z) (P μ z)
      have h' := abs_sub_le (normalizedPotential ν z) (P μ z) (normalizedPotential μ z)
      rw [abs_sub_comm (normalizedPotential ν z) (P ν z)] at h
      dsimp [E, Real.norm_eq_abs]
      linarith
    _ = ((∫ z in D, E ν z) + ∫ z in D, ‖P ν z - P μ z‖) + ∫ z in D, E μ z := by
      have hj : Integrable (fun z => E ν z + ‖P ν z - P μ z‖) (volume.restrict D) :=
        e₁.1.add hmid
      rw [integral_add hj e₂.1, integral_add e₁.1 hmid]
    _ ≤ _ := by
      have h₁ : (∫ z in D, E ν z) ≤ (Real.pi * δ^2 / 2) * (ν.mass : ℝ) := e₁.2
      have h₂ : (∫ z in D, E μ z) ≤ (Real.pi * δ^2 / 2) * (μ.mass : ℝ) := e₂.2
      change _ ≤ (∫ z in D, ‖P ν z - P μ z‖) + _
      linarith [show (Real.pi * δ^2 / 2) * ((ν.mass : ℝ) + (μ.mass : ℝ)) =
        _ by rw [mul_add]]

/-- Arbitrary weak convergence of finite planar measures implies local L¹ convergence of the
normalized logarithmic potentials. Individual source points may escape to infinity. -/
theorem normalized_potential_local_L1 {μs : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    (hμ : Tendsto μs atTop (𝓝 μ)) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      |normalizedPotential (μs n) z - normalizedPotential μ z|) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := 2 * (μ.mass : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hsmall : 0 < min 1 (ε / (Real.pi * M)) :=
    lt_min zero_lt_one (div_pos hε (mul_pos Real.pi_pos hM))
  obtain ⟨δ, hd, hs⟩ := exists_between hsmall
  have hd₁ : δ ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have herr : (Real.pi * δ^2 / 2) * M < ε / 2 := by
    have h₁ := (lt_div_iff₀ (mul_pos Real.pi_pos hM)).mp (hs.trans_le (min_le_right _ _))
    have h₂ : δ^2 ≤ δ := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (mul_pos Real.pi_pos hM).le]
  have hm : ∀ᶠ n in atTop, (μs n).mass ≤ μ.mass + 1 :=
    hμ.mass.eventually_le_const (by simp)
  have ht := (truncated_potential_local_L1 hd hd₁ hR hμ).eventually_lt_const (half_pos hε)
  filter_upwards [hm, ht] with n hn htn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  have hn' : ((μs n).mass : ℝ) ≤ (μ.mass : ℝ) + 1 := by exact_mod_cast hn
  have hnm : ((μs n).mass : ℝ) + (μ.mass : ℝ) ≤ M := by dsimp [M]; linarith
  have eb := mul_le_mul_of_nonneg_left hnm (show 0 ≤ Real.pi * δ^2 / 2 by positivity)
  linarith [three_potential_errors (μs n) μ hd hd₁ R]

theorem Prepares.normalized_potential_local_L1 {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ}
    (hP : Prepares P μ) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      |normalizedPotential (zeroMeasure n (P n)) z - normalizedPotential μ z|) atTop (𝓝 0) :=
  ZeroEvolution.normalized_potential_local_L1 hP.2 hR

/-- Local L¹ convergence of the normalized logarithms of the preparing polynomials themselves. -/
theorem Prepares.normalized_log_polynomial_local_L1 {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ}
    (hP : Prepares P μ) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ∫ z in Metric.closedBall (0 : ℂ) R,
      |(n : ℝ)⁻¹ * (Real.log ‖(P n).eval z‖ - Real.log ‖(P n).leadingCoeff‖ -
        ((P n).roots.map (fun b => Real.log (max 1 ‖b‖))).sum) - normalizedPotential μ z|)
      atTop (𝓝 0) := by
  apply (hP.normalized_potential_local_L1 hR).congr
  intro n
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (polynomialPotential_ae n (P n) (hP.1 n).1)] with z hz
  simp only [normalizedPotential] at *
  rw [hz]

end ZeroEvolution
