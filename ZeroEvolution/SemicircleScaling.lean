/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SemicircleOrder
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace ZeroEvolution

theorem semicircleDensity_dilate {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (x : ℝ) :
    R*semicircleDensity (R^2*d) (R*x) = semicircleDensity d x := by
  unfold semicircleDensity
  rw [show 4*(R^2*d)-(R*x)^2 = R^2*(4*d-x^2) by ring,
    Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hR.le]
  field_simp [hR.ne',hd.ne',Real.pi_ne_zero] <;> ring

theorem semicircle_integral_dilate {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (F : ℝ → ℝ) :
    (∫ x, F (R*x) ∂(semicircle d hd : Measure ℝ)) =
      ∫ x, F x ∂(semicircle (R^2*d) (mul_pos (sq_pos_of_pos hR) hd) : Measure ℝ) := by
  change (∫ x, F (R*x) ∂volume.withDensity _) = ∫ x, F x ∂volume.withDensity _
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold semicircleDensity; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (by unfold semicircleDensity; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hρ (u : ℝ) (hu : 0 < u) (x : ℝ) : 0 ≤ semicircleDensity u x := by unfold semicircleDensity; positivity
  simp only [ENNReal.toReal_ofReal (hρ d hd _),ENNReal.toReal_ofReal (hρ _ (mul_pos (sq_pos_of_pos hR) hd) _),smul_eq_mul]
  calc
    _ = ∫ x : ℝ, R * (semicircleDensity (R^2*d) (R*x)*F (R*x)) :=
      integral_congr_ae (.of_forall fun x => by dsimp only; rw [← mul_assoc,semicircleDensity_dilate hR hd])
    _ = _ := by
      rw [integral_const_mul,Measure.integral_comp_mul_left (fun x => semicircleDensity (R^2*d) x*F x) R,
        abs_of_pos (inv_pos.mpr hR),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]

theorem semicircle_real_dilate {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    (semicircle d hd).map (R*·) = semicircle (R^2*d) (mul_pos (sq_pos_of_pos hR) hd) := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro F
  rw [FiniteMeasure.toMeasure_map,integral_map (by fun_prop) F.continuous.aestronglyMeasurable]
  exact semicircle_integral_dilate hR hd F

theorem semicirclePotential_dilate {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (w : ℂ) :
    semicirclePotential (R^2*d) (mul_pos (sq_pos_of_pos hR) hd) ((R:ℂ)*w) =
      log R + semicirclePotential d hd w := by
  unfold semicirclePotential
  rw [← semicircle_integral_dilate hR hd]
  have hm : (semicircle d hd : Measure ℝ).real univ = 1 := by
    change ((semicircle d hd).mass:ℝ) = 1
    exact_mod_cast (semicircle_transform hd).1
  have hn : ∀ᵐ t ∂(semicircle d hd : Measure ℝ), t ≠ w.re :=
    (withDensity_absolutelyContinuous volume _).ae_le (volume.ae_ne w.re)
  calc
    _ = ∫ t : ℝ, log R+log ‖w-(t:ℂ)‖ ∂(semicircle d hd : Measure ℝ) := by
      apply integral_congr_ae
      filter_upwards [hn] with t ht
      have hne : w-(t:ℂ) ≠ 0 := fun e => ht (by simpa using congrArg Complex.re (sub_eq_zero.mp e).symm)
      rw [Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
        Real.log_mul hR.ne' (norm_ne_zero_iff.mpr hne)]
    _ = _ := by rw [integral_add (integrable_const _) (semicircle_log_integrable hd w),integral_const,hm,one_smul]

end ZeroEvolution
