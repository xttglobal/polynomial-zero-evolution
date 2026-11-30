/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

noncomputable section
open Complex Real Filter Set Metric
open scoped Topology
namespace ZeroEvolution

def rationalKernel (y : ℂ) : ℝ := Real.log ‖(1+y)^2/(1+2*y)‖

/-- Cubic error at the double zero of the rational logarithmic phase. -/
theorem rationalKernel_cubic {y : ℂ} (hy : ‖y‖ ≤ 1/4) :
    |rationalKernel y - (y^2).re| ≤ 5*‖y‖^3 := by
  have hd : 1/2 ≤ ‖1+2*y‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-(2*y))
    simp [norm_mul] at h
    linarith
  have hd' : (1+2*y) ≠ 0 := norm_pos_iff.mp (by linarith)
  let u := y^2/(1+2*y)
  have hu : ‖u‖ ≤ 2*‖y‖^2 := by
    dsimp [u]
    rw [norm_div, norm_pow, div_le_iff₀ (by linarith : 0 < ‖1+2*y‖)]
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg ‖y‖)]
  have hy0 := norm_nonneg y
  have hu' : ‖u‖ ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_left hy hy0]
  have huId : u*(1+2*y) = y^2 := div_mul_cancel₀ _ hd'
  have he : (1+y)^2/(1+2*y) = 1+u := (div_eq_iff hd').mpr (by linear_combination -huId)
  have herr : ‖Complex.log (1+u) - u‖ ≤ ‖u‖^2 := by
    apply (Complex.norm_log_one_add_sub_self_le (by linarith : ‖u‖ < 1)).trans
    rw [← div_eq_mul_inv, div_le_iff₀ (by norm_num : (0:ℝ)<2), div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hu' (sq_nonneg ‖u‖)]
  have hdiff : u-y^2 = -(2*y*u) := by linear_combination huId
  have hRe : |rationalKernel y - (y^2).re| ≤ ‖Complex.log (1+u) - y^2‖ := by
    rw [rationalKernel, he, ← Complex.log_re, ← Complex.sub_re]
    exact abs_re_le_norm _
  calc
    _ ≤ ‖Complex.log (1+u)-y^2‖ := hRe
    _ ≤ ‖Complex.log (1+u)-u‖ + ‖u-y^2‖ := norm_sub_le_norm_sub_add_norm_sub .. 
    _ ≤ ‖u‖^2 + 2*‖y‖*‖u‖ := by simp only [hdiff, norm_neg, norm_mul, Complex.norm_ofNat]; linarith
    _ ≤ 5*‖y‖^3 := by
      have h₂ := mul_le_mul_of_nonneg_right hu (norm_nonneg u)
      have h₃ := mul_le_mul_of_nonneg_left hu (sq_nonneg ‖y‖)
      have h₄ := mul_le_mul_of_nonneg_right hy (pow_nonneg hy0 3)
      nlinarith [mul_le_mul_of_nonneg_left hu hy0]

/-- Kernel perturbation on a disk centered at the target. The right hand side
is independent of the target point inside the disk. -/
theorem distantKernel_uniform_bound {R D h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (hR : 4*R ≤ D) {z : ℂ} (hz : ‖z‖ ≤ R) :
    |D^2/(2*h) * rationalKernel (-z/D) - (z^2).re/(2*h)| ≤
      5*R^3/(2*h*D) := by
  have hn : ‖-z/(D:ℂ)‖ = ‖z‖/D := by simp [Complex.norm_real, abs_of_pos hD]
  have hy : ‖-z/(D:ℂ)‖ ≤ 1/4 := by rw [hn, div_le_iff₀ hD]; linarith
  have he : ((-z/(D:ℂ))^2).re = (z^2).re / D^2 := by
    rw [div_pow, neg_sq, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  have he₁ := rationalKernel_cubic hy
  rw [hn, he] at he₁
  have h₀ : 0 ≤ D^2/(2*h) := by positivity
  rw [show D^2/(2*h)*rationalKernel (-z/(D:ℂ)) - (z^2).re/(2*h) =
      D^2/(2*h)*(rationalKernel (-z/(D:ℂ))-(z^2).re/D^2) by field_simp <;> ring,
    abs_mul, abs_of_nonneg h₀]
  apply (mul_le_mul_of_nonneg_left he₁ h₀).trans
  have hr : ‖z‖^3 ≤ R^3 := by gcongr
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg D)]

/-- On the ray to the left of the pole, the auxiliary rational term is nonnegative. -/
theorem rationalKernel_real_nonnegative {y : ℝ} (hy : 0 < 1+2*y) :
    0 ≤ rationalKernel (y:ℂ) := by
  apply Real.log_nonneg
  have h : 1 ≤ (1+y)^2/(1+2*y) := (le_div_iff₀ hy).mpr (by nlinarith [sq_nonneg y])
  norm_cast
  simpa [Complex.norm_real, abs_of_pos (zero_lt_one.trans_le h), abs_of_pos hy] using h

/-- The radial extension of an arc incurs no positive quadratic-logarithmic
cost once c ≥ 1 and the radius increases. -/
theorem heat_radial_extension {r c : ℝ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    Real.log r - c*(r^2-1) ≤ 0 := by
  have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hr)
  have h' : 0 ≤ r^2-1 := by nlinarith [sq_nonneg (r-1)]
  nlinarith [mul_le_mul_of_nonneg_right hc h', sq_nonneg (r-1)]

end ZeroEvolution
