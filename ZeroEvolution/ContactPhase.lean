/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactJensen
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
open MeasureTheory Metric Real Set
open scoped Topology
namespace ZeroEvolution

private abbrev HaarAngle := (volume : Measure ℝ).restrict (Ioc 0 (2*π))

private def combinationLog (a b : ℂ) (t : ℝ) :=
  log ‖a + b * circleMap 0 1 t‖

private def largestLog (a b : ℂ) := log (max ‖a‖ ‖b‖)

private theorem haarAngle_real : HaarAngle.real univ = 2*π := by
  rw [HaarAngle, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le two_pi_pos.le, sub_zero]

/-- Jensen's formula in the scalar phase gives the exact pointwise logarithmic maximum. -/
private theorem phase_mean (a b : ℂ) :
    Integrable (combinationLog a b) HaarAngle ∧
    (∫ t, combinationLog a b t ∂HaarAngle) = 2*π * largestLog a b := by
  by_cases hb : b = 0
  · subst b
    have hc : combinationLog a 0 = fun _ => log ‖a‖ := by funext t; simp [combinationLog]
    rw [hc]
    exact ⟨integrable_const _, by rw [integral_const, smul_eq_mul, haarAngle_real]; simp [largestLog]⟩
  let q := -a / b
  let l := fun t => log ‖circleMap 0 1 t - q‖
  have he : combinationLog a b =ᵐ[HaarAngle] fun t => log ‖b‖ + l t := by
    have hf := ((Set.countable_singleton q).preimage_circleMap 0 one_ne_zero).ae_notMem HaarAngle
    filter_upwards [hf] with t ht
    have hq : circleMap 0 1 t ≠ q := ht
    have h₁ : a+b*circleMap 0 1 t = b*(circleMap 0 1 t - q) := by dsimp [q]; field_simp; ring
    simp [combinationLog, l, h₁, norm_mul, log_mul (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq))]
  have hi : Integrable l HaarAngle := (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
    (circleIntegrable_log_norm_sub_const (c := 0) (a := q) 1)
  have h := circleAverage_log_norm_sub_const_eq_posLog (a := q)
  rw [circleAverage, intervalIntegral.integral_of_le two_pi_pos.le, smul_eq_mul] at h
  change (2*π)⁻¹ * (∫ t, l t ∂HaarAngle) = _ at h
  have heq : (∫ t, l t ∂HaarAngle) = (2*π)*log (max 1 ‖q‖) := by
    rw [posLog_eq_log_max_one (norm_nonneg q)] at h
    field_simp at h
    linarith
  refine ⟨((integrable_const _).add hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add (integrable_const _) hi, integral_const, smul_eq_mul,
    haarAngle_real, heq, ← mul_add, largestLog, ← log_mul (norm_ne_zero_iff.mpr hb) (lt_max_of_lt_left zero_lt_one).ne']
  congr 2
  rw [mul_max_of_nonneg _ _ (norm_nonneg b), mul_one, show ‖q‖ = ‖a‖/‖b‖ by simp [q],
    ← mul_div_assoc, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hb), max_comm]

private def phaseError (a b : ℂ) (t : ℝ) := combinationLog a b t - largestLog a b

private theorem phase_error_bound (a b : ℂ) :
    Integrable (phaseError a b) HaarAngle ∧
    (∫ t, |phaseError a b t| ∂HaarAngle) ≤ (2*π)*(2*log 2) := by
  obtain ⟨hi, hm⟩ := phase_mean a b
  have hI : Integrable (phaseError a b) HaarAngle := hi.sub (integrable_const _)
  have hzero : (∫ t, phaseError a b t ∂HaarAngle) = 0 := by
    unfold phaseError
    rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul, haarAngle_real, hm, sub_self]
  have hbound : ∀ᵐ t ∂HaarAngle, phaseError a b t ≤ log 2 := by
    by_cases hb : b = 0
    · simp [hb, phaseError, combinationLog, largestLog, max_eq_left (norm_nonneg a), log_nonneg]
    have hf := ((Set.countable_singleton (-a/b)).preimage_circleMap 0 one_ne_zero).ae_notMem HaarAngle
    filter_upwards [hf] with t ht
    have hn : a+b*circleMap 0 1 t ≠ 0 := by
      intro h0
      apply ht
      change circleMap 0 1 t = -a/b
      apply (eq_div_iff hb).mpr; linear_combination h0
    have hp : 0 < max ‖a‖ ‖b‖ := lt_max_of_lt_right (norm_pos_iff.mpr hb)
    have hnorm : ‖a+b*circleMap 0 1 t‖ ≤ 2*max ‖a‖ ‖b‖ := by
      have h := norm_add_le a (b*circleMap 0 1 t)
      rw [norm_mul, norm_circleMap_zero, abs_one, mul_one] at h
      linarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
    have h := Real.log_le_log (norm_pos_iff.mpr hn) hnorm
    rw [Real.log_mul (by norm_num) hp.ne'] at h
    dsimp [phaseError, largestLog, combinationLog]
    linarith
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ t, 2*log 2 - phaseError a b t ∂HaarAngle := by
      apply integral_mono_ae hI.abs ((integrable_const _).sub hI)
      filter_upwards [hbound] with t ht
      change |phaseError a b t| ≤ 2*log 2 - phaseError a b t
      apply abs_le.mpr; constructor <;> linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
    _ = _ := by rw [integral_sub (integrable_const _) hI, integral_const, smul_eq_mul, haarAngle_real, hzero, sub_zero]

/-- For two measurable fields and any finite target measure, a single phase realizes
their maximal logarithmic height up to a uniform integrated error. The selected
phase is fixed across the entire target. -/
theorem exists_phase_log_max {A B : ℂ → ℂ} (hA : Measurable A) (hB : Measurable B)
    (μ : Measure ℂ) [IsFiniteMeasure μ] :
    ∃ t ∈ Ioc 0 (2*π), Integrable (fun z => |log ‖A z + B z * circleMap 0 1 t‖ -
      log (max ‖A z‖ ‖B z‖)|) μ ∧ (∫ z, |log ‖A z + B z * circleMap 0 1 t‖ -
      log (max ‖A z‖ ‖B z‖)| ∂μ) ≤ (2*log 2)*μ.real univ := by
  let G (t : ℝ) (z : ℂ) := |phaseError (A z) (B z) t|
  have hm : Measurable (Function.uncurry G) := by
    dsimp [G, phaseError, combinationLog, largestLog, Function.uncurry]; fun_prop
  have hprod : Integrable (Function.uncurry G) (HaarAngle.prod μ) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun a => (phase_error_bound (A a) (B a)).1.abs, ?_⟩
    apply (integrable_const ((2*π)*(2*log 2))).mono' hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    apply ae_of_all
    intro z
    simp only [Function.uncurry_apply_pair, G, Real.norm_eq_abs, abs_abs,
      abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    exact (phase_error_bound (A z) (B z)).2
  have hpos : (volume : Measure ℝ) (Ioc 0 (2*π)) ≠ 0 := by simp [Real.volume_Ioc, Real.pi_pos]
  have hpos' := (measure_le_setAverage_pos hpos measure_Ioc_lt_top.ne hprod.integral_prod_left).ne'
  obtain ⟨t, ⟨ht,he⟩, hi⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos'
    (ae_restrict_of_ae_restrict_of_subset (fun _ hz => hz.1) hprod.prod_right_ae)
  refine ⟨t, ht, hi, he.trans ?_⟩
  rw [setAverage_eq, smul_eq_mul, Real.volume_real_Ioc_of_le two_pi_pos.le, sub_zero]
  change (2*π)⁻¹ * (∫ t, ∫ z, G t z ∂μ ∂HaarAngle) ≤ _
  rw [integral_integral_swap hprod]
  calc
    _ ≤ (2*π)⁻¹ * (∫ _, (2*π)*(2*log 2) ∂μ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono hprod.integral_prod_right (integrable_const _) (fun z => (phase_error_bound (A z) (B z)).2)
    _ = _ := by rw [integral_const, smul_eq_mul]; field_simp

end ZeroEvolution
