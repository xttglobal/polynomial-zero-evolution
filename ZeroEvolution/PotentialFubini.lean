/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.LogKernel
import ZeroEvolution.LogTruncation
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section
open MeasureTheory Set

namespace ZeroEvolution

/-- A uniform spatial L¹ error for individual poles bounds the error after mixing
with a finite measure. Only the truncated kernel must be integrable at every target;
Fubini supplies integrability of the untruncated kernel almost everywhere. -/
theorem potential_error_of_uniform_kernel_error
    {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
    (ν : Measure X) [SFinite ν] (μ : Measure B) [IsFiniteMeasure μ]
    (T K : X → B → ℝ) (C : ℝ)
    (hm : Measurable (fun p : X × B ↦ T p.1 p.2 - K p.1 p.2))
    (hT : ∀ z, Integrable (T z) μ)
    (hI : ∀ b, Integrable (fun z ↦ |T z b - K z b|) ν)
    (hC : ∀ b, ∫ z, |T z b - K z b| ∂ν ≤ C) :
    Integrable (fun z ↦ (∫ b, T z b ∂μ) - ∫ b, K z b ∂μ) ν ∧
    (∀ s : Set X, ∫ z in s, |(∫ b, T z b ∂μ) - ∫ b, K z b ∂μ| ∂ν ≤
      C * μ.real univ) := by
  let D : X × B → ℝ := fun p ↦ T p.1 p.2 - K p.1 p.2
  have hmD : Measurable D := hm
  have hD : Integrable D (ν.prod μ) := by
    apply (integrable_prod_iff' hmD.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun b ↦ ?_), ?_⟩
    · apply (integrable_norm_iff (hmD.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mp
      exact hI b
    · apply (integrable_const C).mono' hmD.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      filter_upwards with b
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
      exact hC b
  have hEq : (fun z ↦ (∫ b, T z b ∂μ) - ∫ b, K z b ∂μ) =ᵐ[ν]
      (fun z ↦ ∫ b, D (z,b) ∂μ) := by
    filter_upwards [hD.prod_right_ae] with z hz
    have hK : Integrable (K z) μ := by
      apply ((hT z).sub hz).congr
      exact ae_of_all _ (fun b ↦ sub_sub_cancel (T z b) (K z b))
    exact (integral_sub (hT z) hK).symm
  have hpot := hD.integral_prod_left.congr hEq.symm
  refine ⟨hpot, fun s ↦ ?_⟩
  calc
    _ ≤ ∫ z, |(∫ b, T z b ∂μ) - ∫ b, K z b ∂μ| ∂ν :=
      setIntegral_le_integral hpot.abs (ae_of_all _ (fun _ ↦ abs_nonneg _))
    _ = ∫ z, |∫ b, D (z,b) ∂μ| ∂ν := integral_congr_ae (hEq.fun_comp abs)
    _ ≤ ∫ z, ∫ b, ‖D (z,b)‖ ∂μ ∂ν := integral_mono hD.integral_prod_left.abs
      hD.integral_norm_prod_left (fun _ ↦ abs_integral_le_integral_abs)
    _ = ∫ b, ∫ z, ‖D (z,b)‖ ∂ν ∂μ := integral_integral_swap hD.norm
    _ ≤ ∫ _, C ∂μ := integral_mono hD.integral_norm_prod_right (integrable_const _) hC
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Spatial L¹ truncation of the normalized logarithmic potential of any finite
measure. The error estimate is uniform in the target set and in the pole locations. -/
theorem truncated_potential_error (μ : Measure ℂ) [IsFiniteMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (s : Set ℂ) :
    IntegrableOn (fun z ↦ |(∫ b, truncatedLogKernel δ z b ∂μ) -
      ∫ b, Real.log ‖z - b‖ - Real.log (max 1 ‖b‖) ∂μ|) s ∧
    (∫ z in s, |(∫ b, truncatedLogKernel δ z b ∂μ) -
      ∫ b, Real.log ‖z - b‖ - Real.log (max 1 ‖b‖) ∂μ|) ≤
      (Real.pi * δ ^ 2 / 2) * μ.real univ := by
  let K (z b : ℂ) := Real.log ‖z - b‖ - Real.log (max 1 ‖b‖)
  have h := potential_error_of_uniform_kernel_error (volume : Measure ℂ) μ
    (truncatedLogKernel δ) K (Real.pi * δ ^ 2 / 2) (by
      simp only [truncatedLogKernel, K, sub_sub_sub_cancel_right]
      fun_prop) (fun z ↦ by
        apply (integrable_const (Real.log ((1 + ‖z‖) / δ))).mono'
        · exact ((continuous_truncatedLogKernel hδ).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · exact ae_of_all _ (norm_truncatedLogKernel hδ hδ₁ le_rfl)) (fun b ↦ by
          simpa only [truncatedLogKernel, K, sub_sub_sub_cancel_right] using
            integrable_logTruncation hδ b) (fun b ↦ by
          simpa only [truncatedLogKernel, K, sub_sub_sub_cancel_right] using
            (integral_logTruncation hδ b).le)
  exact ⟨h.1.abs.integrableOn, h.2 s⟩
end ZeroEvolution
