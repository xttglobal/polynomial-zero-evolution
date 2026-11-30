/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HallHo
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Filter MeasureTheory Complex
open scoped Topology NNReal
namespace ZeroEvolution

/-- The real differential with complex Cauchy gradient m. -/
def realDifferential (m : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ m)

@[simp] theorem realDifferential_apply (m v : ℂ) : realDifferential m v = (m*v).re := rfl

/-- The sharp global Taylor error from the Lipschitz constant of the complex gradient.
No second derivative or pointwise Hessian is needed. -/
theorem potential_remainder {L : ℝ≥0} {m : ℂ → ℂ} {U : ℂ → ℝ}
    (hm : LipschitzWith L m) (hU : ∀ p, HasFDerivAt U (realDifferential (m p)) p) (p v : ℂ) :
    |U (p+v) - U p - (m p*v).re| ≤ L * ‖v‖^2 / 2 := by
  let g := fun t : ℝ => ((m (p+t • v)-m p)*v).re
  have hgc : Continuous g :=
    Complex.continuous_re.comp (((hm.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).mul
      continuous_const)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => U (p+t • v) - t*(m p*v).re) (g t) t := by
    have hline : HasDerivAt (fun t : ℝ => p+t • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add p
    simpa using! (show HasDerivAt _ _ t from ((hU _).comp_hasDerivAt t hline).sub
      ((hasDerivAt_id' t).mul_const (m p*v).re)) |>.congr_deriv (by simp [g, sub_mul])
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) (hgc.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero, zero_mul, sub_zero, one_mul] at hI
  rw [sub_right_comm, ← hI, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  calc
    _ ≤ ∫ t in (0:ℝ)..1, t * (L*‖v‖^2) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hgc.norm.intervalIntegrable ..)
        ((continuous_id.mul continuous_const).intervalIntegrable ..)
      intro t ht
      have h := hm.dist_le_mul (p+t • v) p
      simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
      exact (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul]
        change _ ≤ t*(L*‖v‖^2)
        nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg v)])
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

/-- Negative-real-time heat phase. The horizontal and vertical estimates identify
the crossing barrier in the strict Hall–Ho disk. -/
def heatPhase (U : ℂ → ℝ) (h : ℝ) (w z : ℂ) := U z + ((z-w)^2).re/(2*h)

theorem saddle_estimates {L : ℝ≥0} {m : ℂ → ℂ} {U : ℂ → ℝ}
    (hm : LipschitzWith L m) (hU : ∀ p, HasFDerivAt U (realDifferential (m p)) p)
    {h : ℝ} (hh : 0 < h) (p : ℂ) (x : ℝ) :
    let w := p + h * m p
    heatPhase U h w (p+x) ≥ heatPhase U h w p + (1/h-L)*x^2/2 ∧
    heatPhase U h w (p+x*I) ≤ heatPhase U h w p - (1/h-L)*x^2/2 := by
  dsimp only
  have hx := abs_le.mp (potential_remainder hm hU p (x : ℂ))
  have hy := abs_le.mp (potential_remainder hm hU p (x*I))
  simp only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero, zero_sub] at hx hy
  unfold heatPhase
  simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hh.le,
    mul_le_mul_of_nonneg_left hy.2 hh.le]

end ZeroEvolution
