/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessSphere

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace ZeroEvolution

/-- Dominated convergence for the truncated kernels also works for an output that
has lost mass at infinity. Only a mass bound and convergence of the tests are needed. -/
theorem truncated_potential_local_L1_of_pointwise {δ R : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hR : 0 ≤ R) {μs : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    {M : ℝ} (hm : ∀ᶠ n in atTop, ((μs n).mass : ℝ) ≤ M)
    (hpt : ∀ z, Tendsto (fun n => ∫ b, truncatedLogKernel δ z b ∂(μs n : Measure ℂ))
      atTop (𝓝 (∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ)))) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      ‖(∫ b, truncatedLogKernel δ z b ∂(μs n : Measure ℂ)) -
        ∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ)‖) atTop (𝓝 0) := by
  let P (ν : FiniteMeasure ℂ) (z : ℂ) := ∫ b, truncatedLogKernel δ z b ∂(ν : Measure ℂ)
  let C := Real.log ((1+R)/δ)
  have hC : 0 ≤ C := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hmeas (ν : FiniteMeasure ℂ) : StronglyMeasurable (P ν) :=
    (continuous_truncatedLogKernel hδ).stronglyMeasurable.integral_prod_right'
  have hbound (ν : FiniteMeasure ℂ) {z : ℂ} (hz : ‖z‖ ≤ R) :
      ‖P ν z‖ ≤ C * (ν.mass : ℝ) :=
    norm_integral_le_of_norm_le_const (ae_of_all _ (norm_truncatedLogKernel hδ hδ₁ hz))
  let σ := volume.restrict (Metric.closedBall (0 : ℂ) R)
  haveI : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall _ _).measure_lt_top.ne
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := σ)
    (F := fun n z => ‖P (μs n) z - P μ z‖) (f := fun _ => (0:ℝ))
    (fun _ => C * M + C * (μ.mass : ℝ))
    (Eventually.of_forall (fun n => ((hmeas _).sub (hmeas _)).norm.aestronglyMeasurable))
    (by
      filter_upwards [hm] with n hn
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall] with z hz
      have hz' : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans
        (add_le_add ((hbound _ hz').trans (mul_le_mul_of_nonneg_left hn hC)) (hbound _ hz')))
    (integrable_const _)
    (ae_of_all _ fun z => by
      simpa [P] using ((hpt z).sub_const
        (P μ z)).norm)
  simpa [P, σ] using lim

/-- Weak convergence on the compactified plane gives local L¹ convergence to the
potential of the finite part. The atom at infinity has zero normalized kernel. -/
theorem compactified_potential_local_L1 {μs : ℕ → FiniteMeasure ℂ} {σ : FiniteMeasure PoleSphere}
    (hμ : Tendsto (fun n => compactifyPoles (μs n)) atTop (𝓝 σ)) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      |normalizedPotential (μs n) z - normalizedPotential (finitePoles σ) z|) atTop (𝓝 0) := by
  let μ := finitePoles σ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := (σ.mass : ℝ) + (μ.mass : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hsmall : 0 < min 1 (ε / (Real.pi * M)) :=
    lt_min zero_lt_one (div_pos hε (mul_pos Real.pi_pos hM))
  obtain ⟨δ, hd, hs⟩ := exists_between hsmall
  have hd₁ : δ ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have herr : (Real.pi * δ^2 / 2) * M < ε / 2 := by
    have h₁ := (lt_div_iff₀ (mul_pos Real.pi_pos hM)).mp (hs.trans_le (min_le_right _ _))
    have h₂ : δ^2 ≤ δ := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (mul_pos Real.pi_pos hM).le]
  have hm : ∀ᶠ n in atTop, (μs n).mass ≤ σ.mass + 1 := by
    simpa only [compactifyPoles_mass] using hμ.mass.eventually_le_const (show σ.mass < σ.mass+1 by simp)
  have hm' : ∀ᶠ n in atTop, ((μs n).mass : ℝ) ≤ (σ.mass : ℝ)+1 := by
    filter_upwards [hm] with n hn
    exact_mod_cast hn
  have ht := (truncated_potential_local_L1_of_pointwise hd hd₁ hR hm' (sphere_truncated_limit hμ hd)).eventually_lt_const (half_pos hε)
  filter_upwards [hm, ht] with n hn htn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  have hn' : ((μs n).mass : ℝ) ≤ (σ.mass : ℝ) + 1 := by exact_mod_cast hn
  have hnm : ((μs n).mass : ℝ) + (μ.mass : ℝ) ≤ M := by dsimp [M]; linarith
  have eb := mul_le_mul_of_nonneg_left hnm (show 0 ≤ Real.pi * δ^2 / 2 by positivity)
  linarith [three_potential_errors (μs n) μ hd hd₁ R]


end ZeroEvolution
