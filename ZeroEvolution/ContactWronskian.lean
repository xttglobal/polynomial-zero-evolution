/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactCurvature

noncomputable section
open MeasureTheory Filter Set Real Polynomial Complex InnerProductSpace
open scoped Topology ComplexConjugate Laplacian
namespace ZeroEvolution

def threeValueLog (a b : ℂ[X]) := projectiveLog (a*b*(a+b)) (polynomialWronskian a b*a) (polynomialWronskian a b*b)

private theorem wronskian_common_factor (u a b : ℂ[X]) :
    polynomialWronskian (u*a) (u*b) = u^2*polynomialWronskian a b := by
  simp [polynomialWronskian,derivative_mul]; ring

private theorem curvature_loss {S w D : ℝ} (hS : 0 < S) (hw : 0 ≤ w) (hD : 0 < D) (hb : D ≤ 2*S^3) :
    2*w/S^2 ≤ 2*w^3/(D+w*S)^2+8 := by
  have hN : 0 < D+w*S := by positivity
  have he : 2*w/S^2-2*w^3/(D+w*S)^2 ≤ 4*D/S^3 := by
    apply sub_nonneg.mp
    rw [show 4*D/S^3-(2*w/S^2-2*w^3/(D+w*S)^2) = 2*D^2*(2*D+3*S*w)/(S^3*(D+w*S)^2) by field_simp; ring]
    positivity
  have hh : 4*D/S^3 ≤ 8 := (div_le_iff₀ (pow_pos hS _)).mpr (by linarith)
  linarith

/-- The smooth projective curvature of the low-high Taylor pair is majorized
by that of its three exceptional fibers and their Wronskian up to universal
planar area density. All three fibers are nonzero at the evaluation point. -/
theorem threeValue_curvature (a b : ℂ[X]) (z : ℂ) (ha : a.eval z ≠ 0) (hb : b.eval z ≠ 0)
    (hp : (a+b).eval z ≠ 0) : (Δ (projectiveLog a b 0)) z ≤ (Δ (threeValueLog a b)) z + 8 := by
  let W := polynomialWronskian a b
  let w := ‖W.eval z‖^2
  let S := ‖a.eval z‖^2+‖b.eval z‖^2
  let D := ‖(a*b*(a+b)).eval z‖^2
  have ha' := norm_pos_iff.mpr ha
  have hb' := norm_pos_iff.mpr hb
  have hp' := norm_pos_iff.mpr hp
  have hS : 0 < S := by dsimp [S]; positivity
  have hD : 0 < D := by dsimp only [D]; simp only [eval_mul,norm_mul]; positivity
  have hw : 0 ≤ w := sq_nonneg _
  have hDb : D ≤ 2*S^3 := by
    have haS : ‖a.eval z‖^2 ≤ S := le_add_of_nonneg_right (sq_nonneg _)
    have hbS : ‖b.eval z‖^2 ≤ S := le_add_of_nonneg_left (sq_nonneg _)
    have hpS : ‖(a+b).eval z‖^2 ≤ 2*S := by
      rw [eval_add]; calc _ ≤ (‖a.eval z‖+‖b.eval z‖)^2 := by gcongr; exact norm_add_le ..
                         _ ≤ _ := by dsimp [S]; nlinarith [sq_nonneg (‖a.eval z‖-‖b.eval z‖)]
    simp only [D,eval_mul,norm_mul,mul_pow]
    calc _ ≤ S*S*(2*S) := by gcongr
         _ = _ := by ring
  have hN : ‖(a*b*(a+b)).eval z‖^2+‖(W*a).eval z‖^2+‖(W*b).eval z‖^2 = D+w*S := by
    simp only [D,w,S,eval_mul,norm_mul,mul_pow]; ring
  have ht := laplacian_projectiveLog a b 0 z (by simpa [S] using hS)
  have hT := laplacian_projectiveLog (a*b*(a+b)) (W*a) (W*b) z (hN ▸ add_pos_of_pos_of_nonneg hD (mul_nonneg hw hS.le))
  rw [hN,wronskian_common_factor] at hT
  have hdet : ‖(W^2*polynomialWronskian a b).eval z‖^2 = w^3 := by
    change ‖(W^2*W).eval z‖^2 = (‖W.eval z‖^2)^3
    simp [norm_mul,norm_pow]; ring
  rw [hdet] at hT
  have hcur : (Δ (projectiveLog a b 0)) z = 2*w/S^2 := by simpa [polynomialWronskian,w,W,S] using ht
  have hbig : 2*w^3/(D+w*S)^2 ≤ (Δ (threeValueLog a b)) z := by
    change _ ≤ (Δ (projectiveLog (a*b*(a+b)) (W*a) (W*b))) z
    rw [hT]
    gcongr; linarith [sq_nonneg ‖(polynomialWronskian (a*b*(a+b)) (W*a)).eval z‖,
      sq_nonneg ‖(polynomialWronskian (a*b*(a+b)) (W*b)).eval z‖]
  rw [hcur]; exact (curvature_loss hS hw hD hDb).trans (add_le_add_left hbig _)

/-- The logarithmic error of the polynomial projective curve is bounded by
the logarithm of the three simple-pole density. -/
theorem threeValueLog_error (a b : ℂ[X]) (z : ℂ) (ha : a.eval z ≠ 0) (hb : b.eval z ≠ 0)
    (hp : (a+b).eval z ≠ 0) :
    |threeValueLog a b z-(Real.log ‖a.eval z‖+Real.log ‖b.eval z‖+Real.log ‖(a+b).eval z‖)| ≤
      Real.log (1+threeValueDensity a b z) := by
  let u := ‖a.eval z‖*‖b.eval z‖*‖(a+b).eval z‖
  let v := ‖(polynomialWronskian a b).eval z‖*Real.sqrt (‖a.eval z‖^2+‖b.eval z‖^2)
  have hu : 0 < u := by dsimp [u]; exact mul_pos (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)) (norm_pos_iff.mpr hp)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have he : threeValueLog a b z = (1/2:ℝ)*Real.log (u^2+v^2) := by
    unfold threeValueLog projectiveLog u v
    simp only [eval_mul,norm_mul,mul_pow,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 2; ring
  have hlog : Real.log ‖a.eval z‖+Real.log ‖b.eval z‖+Real.log ‖(a+b).eval z‖ = Real.log u := by
    dsimp only [u]; rw [Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)) (norm_ne_zero_iff.mpr hp),Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
  have h₁ := Real.log_le_log (sq_pos_of_pos hu) (le_add_of_nonneg_right (sq_nonneg v))
  have h₂ := Real.log_le_log (by positivity : 0 < u^2+v^2) (by nlinarith [mul_nonneg hu.le hv] : u^2+v^2 ≤ (u+v)^2)
  rw [Real.log_pow] at h₁ h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  rw [he,hlog,abs_of_nonneg (by linarith : 0 ≤ (1/2:ℝ)*Real.log (u^2+v^2)-Real.log u)]
  change _ ≤ Real.log (1+v/u)
  rw [show 1+v/u = (u+v)/u by field_simp,Real.log_div (add_pos_of_pos_of_nonneg hu hv).ne' hu.ne']
  linarith

end ZeroEvolution
