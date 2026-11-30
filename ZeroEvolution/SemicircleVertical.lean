/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SemicircleDensity
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open Complex Set Filter Metric MeasureTheory
open scoped Topology
namespace ZeroEvolution

theorem real_log_dist_integrable {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Integrable (fun t : ℝ => Real.log |x-t|) (semicircle d hd : Measure ℝ) := by
  have hl : LocallyIntegrable (fun t : ℝ => Real.log |x-t|) volume := by
    intro t
    refine ⟨Icc (t-1) (t+1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t-1 ≤ t+1)).mp
    have h := (intervalIntegral.intervalIntegrable_log' (a := x-(t-1)) (b := x-(t+1))).comp_sub_left x
    simpa [Real.log_abs] using h
  have hc : Continuous (semicircleDensity d) := by unfold semicircleDensity; fun_prop
  have hs : HasCompactSupport (semicircleDensity d) := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0:ℝ) (2*Real.sqrt d)) isClosed_closedBall
    intro t ht
    have h : 2*Real.sqrt d < |t| := by simpa [mem_closedBall,Real.dist_eq] using ht
    have h' := sq_lt_sq' (by linarith [Real.sqrt_nonneg d, abs_nonneg t] : -|t| < 2*Real.sqrt d) h
    simp [semicircleDensity, Real.sqrt_eq_zero_of_nonpos
      (by nlinarith [Real.sq_sqrt hd.le, sq_abs t] : 4*d-t^2 ≤ 0)]
  change Integrable _ (volume.withDensity _)
  rw [integrable_withDensity_iff (by unfold semicircleDensity; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hn (t : ℝ) : 0 ≤ semicircleDensity d t := by unfold semicircleDensity; positivity
  simpa [ENNReal.toReal_ofReal (hn _), smul_eq_mul] using hl.integrable_smul_right_of_hasCompactSupport hc hs

/-- Vertical continuity at a real pole, including the two band edges. -/
theorem semicirclePotential_vertical {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Tendsto (fun y : ℝ => semicirclePotential d hd ((x:ℂ)+(y:ℂ)*I)) (𝓝 0)
      (𝓝 (semicirclePotential d hd (x:ℂ))) := by
  let μ := (semicircle d hd : Measure ℝ)
  let A := 2*Real.sqrt d
  let B := |x|+1+A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hne : ∀ᵐ t ∂μ, t ≠ x := by
    change ∀ᵐ t ∂volume.withDensity _, _
    exact (withDensity_absolutelyContinuous volume _).ae_le (volume.ae_ne x)
  have hlim : Tendsto (fun y : ℝ => (x:ℂ)+(y:ℂ)*I) (𝓝 0) (𝓝 (x:ℂ)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).mul_const I).const_add (x:ℂ)
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => abs (Real.log |x-t|) + B)
  · exact .of_forall fun y => (Real.measurable_log.comp
      (measurable_const.sub Complex.continuous_ofReal.measurable).norm).aestronglyMeasurable
  · filter_upwards [(continuous_abs.continuousAt (x := (0:ℝ))).eventually_lt_const
      (by norm_num : |(0:ℝ)| < 1)] with y hy
    filter_upwards [hne, semicircle_support hd] with t ht ht'
    let z : ℂ := (x:ℂ)+(y:ℂ)*I-t
    have hl : |x-t| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
    have h₀ := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
    have hup : ‖z‖ ≤ B := by
      calc ‖z‖ ≤ ‖(x:ℂ)+(y:ℂ)*I‖ + ‖(t:ℂ)‖ := norm_sub_le _ _
           _ ≤ ‖(x:ℂ)‖ + ‖(y:ℂ)*I‖ + ‖(t:ℂ)‖ := by gcongr; apply norm_add_le
           _ ≤ B := by simp [B, A, norm_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
    change |Real.log ‖z‖| ≤ _
    rw [abs_le]
    constructor
    · linarith [Real.log_le_log h₀ hl, neg_abs_le (Real.log |x-t|)]
    · linarith [Real.log_le_sub_one_of_pos (h₀.trans_le hl), abs_nonneg (Real.log |x-t|)]
  · exact (real_log_dist_integrable hd x).abs.add (integrable_const _)
  · filter_upwards [hne] with t ht
    have h : (x:ℂ)-(t:ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ht.symm
    exact Real.continuousAt_log (norm_ne_zero_iff.mpr h) |>.tendsto.comp (hlim.sub_const (t:ℂ)).norm

end ZeroEvolution
