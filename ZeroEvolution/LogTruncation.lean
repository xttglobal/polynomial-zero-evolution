/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open Set MeasureTheory Real
namespace ZeroEvolution

private def radialError (δ r : ℝ) := |log (max δ r) - log r|

private def weightedError (δ r : ℝ) := r * log δ - r * log r

private theorem continuous_weightedError (δ : ℝ) : Continuous (weightedError δ) :=
  (continuous_id.mul continuous_const).sub continuous_mul_log

private theorem radialError_eqOn (δ : ℝ) :
    EqOn (fun r ↦ r * radialError δ r) ((Ioc 0 δ).indicator (weightedError δ)) (Ioi 0) := by
  intro r (hr : 0 < r)
  by_cases h : r ≤ δ
  · rw [indicator_of_mem (show r ∈ Ioc 0 δ from ⟨hr, h⟩)]
    simp only [radialError, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr (log_le_log hr h)),
      weightedError, mul_sub]
  · rw [indicator_of_notMem (show r ∉ Ioc 0 δ from fun hmem ↦ h hmem.2)]
    simp [radialError, max_eq_right (le_of_not_ge h)]

private theorem weightedError_integral {δ : ℝ} (hδ : 0 < δ) :
    ∫ r in (0 : ℝ)..δ, weightedError δ r = δ ^ 2 / 4 := by
  let F := fun r : ℝ ↦ r * weightedError δ r / 2 + r ^ 2 / 4
  have hcont : Continuous F :=
    ((continuous_id.mul (continuous_weightedError δ)).div_const 2).add
      ((continuous_id.pow 2).div_const 4)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 δ) : HasDerivAt F (weightedError δ r) r := by
    have hw : HasDerivAt (weightedError δ) (log δ - (log r + 1)) r := by
      change HasDerivAt (fun x : ℝ ↦ x * log δ - x * log x) _ r
      simpa only [Pi.sub_def, id_eq, one_mul] using
        (((hasDerivAt_id r).mul_const (log δ)).sub (hasDerivAt_mul_log hr.1.ne'))
    convert! ((((hasDerivAt_id r).mul hw).div_const 2).add
        (((hasDerivAt_id r).pow 2).div_const 4)) using 1
    simp [weightedError]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ.le hcont.continuousOn hd
    ((continuous_weightedError δ).intervalIntegrable ..)]
  simp [F, weightedError]

/-- The absolute error from truncating a planar logarithmic pole is integrable. -/
theorem integrable_logTruncation {δ : ℝ} (hδ : 0 < δ) (b : ℂ) :
    Integrable (fun z : ℂ ↦ |log (max δ ‖z - b‖) - log ‖z - b‖|) := by
  have hi : IntegrableOn (weightedError δ) (Ioc 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
      ((continuous_weightedError δ).intervalIntegrable ..)
  have h0 : Integrable (fun z : ℂ ↦ radialError δ ‖z‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := radialError δ)]
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    exact (integrableOn_congr_fun (radialError_eqOn δ) measurableSet_Ioi).mpr
      ((integrable_indicator_iff measurableSet_Ioc).mpr hi).integrableOn
  exact h0.comp_sub_right b

/-- The whole-plane L¹ truncation error is independent of the pole location.
The radial integration uses only positive radii, accommodating the value of
the real logarithm at zero. -/
theorem integral_logTruncation {δ : ℝ} (hδ : 0 < δ) (b : ℂ) :
    ∫ z : ℂ, |log (max δ ‖z - b‖) - log ‖z - b‖| = π * δ ^ 2 / 2 := by
  change (∫ z : ℂ, (fun w : ℂ ↦ radialError δ ‖w‖) (z - b)) = _
  rw [integral_sub_right_eq_self (fun w : ℂ ↦ radialError δ ‖w‖) b,
    integral_fun_norm_addHaar (volume : Measure ℂ) (radialError δ)]
  have hmass : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
    simp [Measure.real]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul, hmass, nsmul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (radialError_eqOn δ),
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun r hr ↦ hr.1),
    ← intervalIntegral.integral_of_le hδ.le, weightedError_integral hδ]
  ring

end ZeroEvolution
