/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SemicirclePrimitive
import ZeroEvolution.CircleModeComparison

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ZeroEvolution

/-- The square root continued from the open upper half-plane to its edge. -/
def upperRadical (z : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖z‖ + z.re)/2), Real.sqrt ((‖z‖ - z.re)/2)⟩

private theorem upperRadical_sq {z : ℂ} (hz : 0 ≤ z.im) : upperRadical z ^ 2 = z := by
  have h := abs_le.mp (Complex.abs_re_le_norm z)
  have h₁ := Real.sq_sqrt (by linarith [h.1] : 0 ≤ (‖z‖+z.re)/2)
  have h₂ := Real.sq_sqrt (by linarith [h.2] : 0 ≤ (‖z‖-z.re)/2)
  let u := (upperRadical z).re
  let v := (upperRadical z).im
  change u^2 = _ at h₁
  change v^2 = _ at h₂
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hn : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have he : (2*u*v)^2 = z.im^2 := by
    calc
      (2*u*v)^2 = 4*u^2*v^2 := by ring
      _ = z.im^2 := by rw [h₁,h₂]; nlinarith
  have he' : 2*u*v = z.im := (sq_eq_sq₀ (by positivity) hz).mp he
  apply Complex.ext
  · change (upperRadical z ^ 2).re = _
    simp only [sq, Complex.mul_re]
    change u*u-v*v = _
    nlinarith
  · simp only [sq, Complex.mul_im]
    change u*v+v*u = _
    linarith [mul_comm u v]

theorem upperRadical_continuous : Continuous upperRadical := by
  have eq : upperRadical = fun z : ℂ => (Real.sqrt ((‖z‖+z.re)/2) : ℂ) +
      (Real.sqrt ((‖z‖-z.re)/2) : ℂ)*I := by
    funext z
    apply Complex.ext <;> simp [upperRadical]
  rw [eq]
  fun_prop

/-- Exterior coordinate used to approach the nonnegative real axis from above. -/
def upperLabel (d : ℝ) (z : ℂ) := (z + upperRadical (z^2 - 4*(d:ℂ)))/2

theorem upperLabel_continuous (d : ℝ) : Continuous (upperLabel d) := by
  unfold upperLabel
  exact (continuous_id.add (upperRadical_continuous.comp (by fun_prop))).div_const _

theorem upperLabel_exterior {d : ℝ} (hd : 0 < d) {w : ℂ} (hr : 0 ≤ w.re) (hi : 0 < w.im) :
    joukowski d (upperLabel d w) = w ∧ Real.sqrt d < ‖upperLabel d w‖ ∧ 0 < (upperLabel d w).im := by
  let p := upperLabel d w
  have he : 0 ≤ (w^2-4*(d:ℂ)).im := by
    simp [sq, Complex.mul_im]
    positivity
  have hsq := upperRadical_sq he
  have hi' : 0 < p.im := by
    simp only [p, upperLabel, Complex.div_ofNat_im, Complex.add_im]
    exact div_pos (add_pos_of_pos_of_nonneg hi (Real.sqrt_nonneg _)) (by norm_num)
  have hne : p ≠ 0 := fun e => by simp [e] at hi'
  have hq : joukowski d p = w := by
    unfold joukowski
    apply (mul_right_cancel₀ hne)
    rw [add_mul, div_mul_cancel₀ _ hne]
    dsimp [p, upperLabel]
    linear_combination hsq / 4
  have him := congrArg Complex.im hq
  rw [joukowski_im] at him
  have hh : 0 < (1-d/p.normSq)*p.im := him.symm ▸ hi
  have hf : 0 < 1-d/p.normSq := pos_of_mul_pos_left hh hi'.le
  have hn := Complex.normSq_pos.mpr hne
  have hd' : d < p.normSq := (div_lt_one hn).mp (by linarith)
  have hs : Real.sqrt d < ‖p‖ := by
    rw [← Complex.sq_norm] at hd'
    nlinarith [Real.sq_sqrt hd.le, Real.sqrt_nonneg d, norm_nonneg p]
  exact ⟨hq,hs,hi'⟩


private theorem upperRadical_real (a : ℝ) :
    upperRadical (a:ℂ) = ⟨Real.sqrt a, Real.sqrt (-a)⟩ := by
  apply Complex.ext <;> simp only [upperRadical, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  · rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h, add_self_div_two]
    · simp [abs_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h]
  · rcases le_total 0 a with h|h
    · simp [abs_of_nonneg h, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h)]
    · rw [abs_of_nonpos h, show (-a-a)/2 = -a by ring]

theorem upperLabel_real_height {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    upperLabel d (x:ℂ) ≠ 0 ∧
    Real.log ‖upperLabel d (x:ℂ)‖ + d/2*((upperLabel d (x:ℂ))⁻¹^2).re = realModeHeight d x := by
  let p := upperLabel d (x:ℂ)
  have eq : ((x:ℂ)^2-4*(d:ℂ)) = ((x^2-4*d:ℝ):ℂ) := by push_cast; ring
  have hr : p.re = (x+Real.sqrt (x^2-4*d))/2 := by
    change ((↑x+upperRadical ((x:ℂ)^2-4*(d:ℂ)))/2).re = _
    rw [eq,upperRadical_real,Complex.div_ofNat_re,Complex.add_re,Complex.ofReal_re]
  have hi : p.im = Real.sqrt (4*d-x^2)/2 := by
    change ((↑x+upperRadical ((x:ℂ)^2-4*(d:ℂ)))/2).im = _
    rw [eq,upperRadical_real,Complex.div_ofNat_im,Complex.add_im,Complex.ofReal_im,zero_add,neg_sub]
  by_cases hband : x^2 ≤ 4*d
  · have hr' : p.re = x/2 := by simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hband)] using hr
    have hn : p.normSq = d := by
      rw [Complex.normSq_apply, hr', hi]
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr hband)]
    have hn' : ‖p‖ = Real.sqrt d := by rw [← hn, Complex.norm_def]
    have hr2 : (p⁻¹^2).re = (x^2/2-d)/d^2 := by
      rw [sq, Complex.mul_re, Complex.inv_re, Complex.inv_im, hn, hr', hi]
      field_simp
      nlinarith [show Real.sqrt (d*4-x^2)^2 = d*4-x^2 by rw [mul_comm d 4]; exact Real.sq_sqrt (sub_nonneg.mpr hband)]
    change p ≠ 0 ∧ _
    refine ⟨fun e => hd.ne' (by simpa [e] using hn.symm), ?_⟩
    change Real.log ‖p‖ + d/2*(p⁻¹^2).re = _
    rw [hn', hr2, Real.log_sqrt hd.le, realModeHeight, if_pos hband]
    field_simp
    ring
  · let r := (x+Real.sqrt (x^2-4*d))/2
    have hr₀ : 0 < r := by
      dsimp [r]
      have := Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_not_ge hband))
      linarith
    have he : p = (r:ℂ) := by
      apply Complex.ext
      · exact hr
      · simpa [Real.sqrt_eq_zero_of_nonpos (by linarith : 4*d-x^2 ≤ 0)] using hi
    change p ≠ 0 ∧ Real.log ‖p‖ + d/2*(p⁻¹^2).re = _
    rw [he, realModeHeight, if_neg hband]
    change (r:ℂ) ≠ 0 ∧ Real.log ‖(r:ℂ)‖ + d/2*(((r:ℂ)⁻¹)^2).re = Real.log r + d/(2*r^2)
    constructor
    · exact_mod_cast hr₀.ne'
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re]
      ring

end ZeroEvolution
