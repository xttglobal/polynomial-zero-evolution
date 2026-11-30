/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.PotentialMaximum
import ZeroEvolution.SemicircleContinuity

noncomputable section
open Set Filter Complex Metric MeasureTheory Real InnerProductSpace
open scoped Topology
namespace ZeroEvolution

def semicirclePlane (d : ℝ) (hd : 0 < d) := (semicircle d hd).map Complex.ofReal

private theorem norm_offset_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ => Real.log (max 1 |t|)) (semicircle d hd : Measure ℝ) := by
  let μ := (semicircle d hd : Measure ℝ)
  let A := 2*Real.sqrt d
  have hs : ∀ᵐ t ∂μ, t ∈ Icc (-A) A := (semicircle_support hd).mono fun _ h => abs_le.mp h
  have hc : Continuous (fun t : ℝ => Real.log (max 1 |t|)) :=
    (continuous_const.max continuous_abs).log (fun _ => (lt_max_of_lt_left zero_lt_one).ne')
  simpa only [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] using
    hc.continuousOn.integrableOn_compact (μ := μ) (isCompact_Icc (a := -A) (b := A))

theorem semicirclePotential_normalized {d : ℝ} (hd : 0 < d) (z : ℂ) :
    semicirclePotential d hd z = normalizedPotential (semicirclePlane d hd) z +
      ∫ t : ℝ, Real.log (max 1 |t|) ∂(semicircle d hd : Measure ℝ) := by
  unfold normalizedPotential semicirclePlane
  rw [FiniteMeasure.toMeasure_map,integral_map Complex.continuous_ofReal.aemeasurable (by fun_prop)]
  simp only [Complex.norm_real,Real.norm_eq_abs]
  rw [integral_sub (semicircle_log_integrable hd z) (norm_offset_integrable hd),sub_add_cancel]
  rfl

theorem semicirclePotential_circle_mean {d : ℝ} (hd : 0 < d) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ t : ℝ, |t| ≤ 2*Real.sqrt d → r ≤ ‖a-t‖) :
    circleAverage (semicirclePotential d hd) a r = semicirclePotential d hd a := by
  let μ := semicirclePlane d hd
  let c := ∫ t : ℝ, Real.log (max 1 |t|) ∂(semicircle d hd : Measure ℝ)
  have HE : semicirclePotential d hd = normalizedPotential μ + fun _ => c := funext (semicirclePotential_normalized hd)
  rw [HE,circleAverage_add (circleAverage_normalizedPotential μ a hr).1 continuous_const.continuousOn.circleIntegrable',
    circleAverage_const,(circleAverage_normalizedPotential μ a hr).2,Pi.add_apply]
  congr 1
  change (∫ b, meanKernel a r b ∂(semicirclePlane d hd : Measure ℂ)) = normalizedPotential (semicirclePlane d hd) a
  unfold semicirclePlane normalizedPotential
  rw [FiniteMeasure.toMeasure_map,integral_map Complex.continuous_ofReal.aemeasurable
    (by apply Measurable.aestronglyMeasurable; unfold meanKernel; exact Real.measurable_log.comp (by fun_prop)),integral_map Complex.continuous_ofReal.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [semicircle_support hd] with t ht
  simp only [meanKernel,max_eq_right (hsep t ht),Real.log_div (hr.trans_le (hsep t ht)).ne'
    (lt_max_of_lt_left zero_lt_one).ne']

theorem semicirclePotential_mean_outside {d : ℝ} (hd : 0 < d) :
    HasCircleMeanOn (semicirclePotential d hd) {w | 2*Real.sqrt d < ‖w‖} := by
  intro a r hr hball
  apply semicirclePotential_circle_mean hd hr
  intro t ht
  by_contra! h
  have hx : (t:ℂ) ∈ closedBall a r := by
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact h.le
  have H := hball hx
  change 2*Real.sqrt d < ‖(t:ℂ)‖ at H
  simpa [Complex.norm_real,Real.norm_eq_abs,not_lt.mpr ht] using H

theorem semicirclePotential_harmonic_nonreal {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : z.im ≠ 0) :
    HarmonicAt (semicirclePotential d hd) z := by
  let S := {w : ℂ | w.im ≠ 0}
  have hS : S ∈ 𝓝 z := (isOpen_ne.preimage Complex.continuous_im).mem_nhds hz
  have hD : DifferentiableOn ℂ (semicircleComplexLog d hd) S :=
    fun _ hw => (semicircleComplexLog_hasDerivAt hd hw).differentiableAt.differentiableWithinAt
  apply (harmonicAt_congr_nhds (f₂ := fun w => (semicircleComplexLog d hd w).re) _).mpr (hD.analyticAt hS).harmonicAt_re
  filter_upwards [hS] with w hw
  exact (semicircleComplexLog_re hd hw).symm

end ZeroEvolution
