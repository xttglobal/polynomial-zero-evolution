/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.GridMeasures
import ZeroEvolution.HeatScaling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open Set Filter Polynomial Complex MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

theorem unitAt_add (a b : ℝ) : unitAt (a+b) = unitAt a * unitAt b := by
  unfold unitAt
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem angular_rotate (c : ℂ) : angular c = angular (‖c‖:ℝ) := by
  let θ := c.arg/(2*Real.pi)
  have hu : (‖c‖:ℂ)*unitAt θ = c := by
    apply Eq.trans _ (Complex.norm_mul_exp_arg_mul_I c)
    congr 1
    unfold unitAt θ
    congr 1
    push_cast
    field_simp
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  let g (t : ℝ) := f ((‖c‖:ℂ)*unitAt t)
  have hg : Function.Periodic g 1 := by
    intro t
    change f (↑‖c‖ * unitAt (t+1)) = f (↑‖c‖ * unitAt t)
    rw [unitAt_add,show unitAt 1 = 1 by simp [unitAt,Complex.exp_two_pi_mul_I],mul_one]
  have he : (fun t => f (c*unitAt t)) = fun t => g (θ+t) := by
    funext t
    simp [g, unitAt_add, ← mul_assoc, hu]
  rw [integral_angular,integral_angular]
  change (∫ t in (0:ℝ)..1, (fun a => f (c*unitAt a)) t) = _
  rw [he,intervalIntegral.integral_comp_add_left]
  simpa [g] using hg.intervalIntegral_add_eq θ 0

theorem angular_scale (c a : ℂ) : (angular a).map (c*·) = angular (c*a) := by
  apply FiniteMeasure.toMeasure_injective
  simp only [angular,FiniteMeasure.toMeasure_map]
  rw [Measure.map_map (f := fun t : ℝ => a*unitAt t) (g := fun z : ℂ => c*z) (by fun_prop) (continuous_const.mul continuous_unitAt).measurable]
  congr 1
  funext t
  simp [Function.comp_def,mul_assoc]

theorem scaleInput_roots {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    (scaleInput c P).roots = P.roots.map (c*·) := by
  have he := roots_comp_C_mul_X_add_C P c⁻¹ 0 (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))
  simpa [scaleInput,hc,Ring.inverse_eq_inv] using he

theorem scale_measure_injective {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (fun μ : FiniteMeasure ℂ => μ.map (c*·)) := by
  intro μ ν eq
  have inv (μ : FiniteMeasure ℂ) : (μ.map (c*·)).map (c⁻¹*·) = μ := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_map,FiniteMeasure.toMeasure_map,Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def,← mul_assoc,hc]
  simpa only [inv] using congrArg (fun ρ : FiniteMeasure ℂ => ρ.map (c⁻¹*·)) eq

theorem time_scale_factor {τ : ℂ} (hτ : τ ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c‖ = R ∧ c^2 * (-(‖τ‖/R^2:ℝ):ℂ) = τ := by
  let h := ‖τ‖/R^2
  have hh : 0 < h := div_pos (norm_pos_iff.mpr hτ) (sq_pos_of_pos hR)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-τ/(h:ℂ)) zero_lt_two
  have hn : ‖c‖^2 = R^2 := by
    have H := congrArg norm hc
    simp [Complex.norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] at H
    rw [H]
    dsimp [h]
    field_simp
  have hn' := (sq_eq_sq₀ (norm_nonneg c) hR.le).mp hn
  refine ⟨c,norm_pos_iff.mp (hn' ▸ hR),hn',?_⟩
  rw [hc]
  change -τ/(h:ℂ)*(-(h:ℂ)) = τ
  field_simp [show (h:ℂ) ≠ 0 by exact_mod_cast hh.ne']

end ZeroEvolution
