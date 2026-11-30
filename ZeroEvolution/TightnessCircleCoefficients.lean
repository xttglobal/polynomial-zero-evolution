/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessHartogsDisks
import ZeroEvolution.TaylorRecovery
import ZeroEvolution.GridMeasures

noncomputable section
open Filter MeasureTheory Set Metric Polynomial Real
open scoped Topology ENNReal
namespace ZeroEvolution

/-- Jensen's formula for the normalized angular measure on the unit circle. -/
theorem normalizedPotential_angular_one (z : ℂ) : normalizedPotential (angular 1) z = log (max 1 ‖z‖) := by
  have hu (t : ℝ) : unitAt t = circleMap 0 1 ((2*π)*t) := by simp [unitAt,circleMap]
  rw [normalizedPotential,angular, FiniteMeasure.toMeasure_map,
    integral_map (show AEMeasurable (fun t => (1:ℂ)*unitAt t) _ from
      (continuous_const.mul continuous_unitAt).aemeasurable) (by fun_prop)]
  change (∫ t in Ioc (0:ℝ) 1, log ‖z-1*unitAt t‖ - log (max 1 ‖1*unitAt t‖)) = _
  simp only [one_mul,norm_unitAt,max_self,log_one,sub_zero]
  rw [← intervalIntegral.integral_of_le zero_le_one, ← posLog_eq_log_max_one (norm_nonneg _),
    ← circleAverage_log_norm_sub_const_eq_posLog, circleAverage_def]
  simp_rw [hu, norm_sub_rev z]
  simpa only [mul_zero,mul_one] using intervalIntegral.integral_comp_mul_left
    (fun t => log ‖circleMap 0 1 t-z‖) (a := 0) (b := 1) two_pi_pos.ne'

theorem canonicalPotential_angular_one (z : ℂ) : canonicalPotential (angular 1) z = (log (max 1 ‖z‖) : EReal) := by
  let U := fun x : ℂ => log (max 1 ‖x‖)
  have hU : Continuous U := (continuous_const.max continuous_norm).log (fun x => (lt_max_of_lt_left zero_lt_one).ne')
  apply le_antisymm
  · exact canonicalPotential_le_of_uscAt_majorant z (continuous_coe_real_ereal.comp hU).continuousAt.upperSemicontinuousAt
      (ae_of_all _ fun x => (congrArg ((↑) : ℝ → EReal) (normalizedPotential_angular_one x)).le)
  · apply le_iInf
    intro m
    let R := regularizedPotential (angular 1) ((1/2:ℝ)^m)
    have hR : Continuous R := regularizedPotential_continuous _ (pow_pos (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num))
    have hA : ∀ᵐ x : ℂ, U x ≤ R x := by
      filter_upwards [canonicalPotential_ae (angular 1)] with x hx
      have hi : canonicalPotential (angular 1) x ≤ (R x : EReal) :=
        iInf_le (fun j : ℕ => (regularizedPotential (angular 1) ((1/2:ℝ)^j) x : EReal)) m
      rw [hx,normalizedPotential_angular_one] at hi
      exact EReal.coe_le_coe_iff.mp hi
    have hmem := Measure.dense_of_ae hA z
    rw [(isClosed_le hU hR).closure_eq] at hmem
    exact EReal.coe_le_coe_iff.mpr hmem

/-- The maximum of the input normalized modulus converges to one on the unit disk
for every weak preparation of the uniform circle, including unbounded root arrays. -/
theorem Prepares.circle_diskModulus_of_radius {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1)) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    Tendsto (fun n => compactModulus n (P n) (P n) (closedBall 0 r)) atTop (𝓝 1) := by
  have h := diskModulus_tendsto_weak (d := id) (P := P) (Q := P) (fun n => (hp.1 n).1)
    (fun n => (hp.1 n).1) (fun n => (hp.1 n).2.le) hp.2
    (c := 0) (by simp [logOffset,tendsto_const_nhds]) 0 hr
  have he (z : closedBall (0:ℂ) r) : EReal.exp (canonicalPotential (angular 1) z + ((0:ℝ) : EReal)) = 1 := by
    have hz : ‖(z:ℂ)‖ ≤ 1 := (show ‖(z:ℂ)‖ ≤ r by simpa only [dist_zero_right] using mem_closedBall.mp z.property).trans hr₁
    simp [canonicalPotential_angular_one,max_eq_left hz]
  haveI : Nonempty (closedBall (0:ℂ) r) := ⟨⟨0,mem_closedBall_self hr.le⟩⟩
  simpa only [he,iSup_const,id_eq] using h

theorem Prepares.circle_diskModulus {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1)) :
    Tendsto (fun n => compactModulus n (P n) (P n) (closedBall 0 1)) atTop (𝓝 1) :=
  hp.circle_diskModulus_of_radius zero_lt_one le_rfl

theorem coefficient_le_diskModulus (N : ℕ) {P : ℂ[X]} (hp : P ≠ 0) (j : ℕ) :
    ENNReal.ofReal ((‖P.coeff j‖/radialMahler P 1)^((N:ℝ)⁻¹)) ≤ compactModulus N P P (closedBall 0 1) := by
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn ⟨0,mem_closedBall_self zero_le_one⟩ P.continuous.norm.continuousOn
  have h : ‖P.coeff j‖ ≤ ‖P.eval z‖ := by
    simpa using norm_taylor_coeff_le (w := 0) zero_lt_one
      (fun y hy => isMaxOn_iff.mp hm y (sphere_subset_closedBall hy)) j
  apply (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (radialMahler_pos hp zero_lt_one).le)
    (div_le_div_of_nonneg_right h (radialMahler_pos hp zero_lt_one).le) (by positivity : 0 ≤ (N:ℝ)⁻¹))).trans
  exact le_iSup_of_le (⟨z,hz⟩ : closedBall (0:ℂ) 1) le_rfl

/-- Simultaneous subexponential coefficient bound for any preparation. -/
theorem Prepares.circle_coefficients {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j, ‖(P n).coeff j‖ ≤ radialMahler (P n) 1 * exp (n*ε) := by
  have ht : (1:ℝ≥0∞) < ENNReal.ofReal (exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr (one_lt_exp_iff.mpr hε)
  filter_upwards [hp.circle_diskModulus.eventually_lt_const ht,eventually_gt_atTop 0] with n hn hn₀
  intro j
  have hc := (coefficient_le_diskModulus n (hp.1 n).1 j).trans_lt hn
  have hm := radialMahler_pos (hp.1 n).1 zero_lt_one
  have ha : 0 ≤ ‖(P n).coeff j‖/radialMahler (P n) 1 := div_nonneg (norm_nonneg _) hm.le
  have hpow := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg ha _)).mp hc
  have h := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hpow.le (show (0:ℝ) ≤ n by positivity)
  rw [← Real.rpow_mul ha, inv_mul_cancel₀ (by exact_mod_cast hn₀.ne'), Real.rpow_one, ← exp_mul, mul_comm ε] at h
  exact (div_le_iff₀ hm).mp h |>.trans_eq (mul_comm ..)

end ZeroEvolution
