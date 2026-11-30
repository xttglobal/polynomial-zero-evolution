/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactLogDerivative
import ZeroEvolution.LogLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open MeasureTheory Filter Set Real Polynomial Complex InnerProductSpace
open scoped Topology ComplexConjugate Laplacian
namespace ZeroEvolution

private def D (v : ℂ) (f : ℂ → ℝ) (x : ℂ) := fderiv ℝ f x v

private theorem lap_dirs {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) :
    (Δ f) x = D 1 (D 1 f) x+D I (D I f) x := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h (v : ℂ) : D v (D v f) x = fderiv ℝ (fderiv ℝ f) x v v := by
    unfold D
    rw [fderiv_clm_apply (u := fun _ => v) (hc.differentiableAt (by norm_num)) (differentiableAt_const _)]
    simp
  simp [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,h]

private theorem lap_half_log {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) {x : ℂ} (h : f x ≠ 0) :
    (Δ (fun z => (1/2:ℝ)*Real.log (f z))) x =
      (f x*(Δ f) x-(D 1 f x)^2-(D I f x)^2)/(2*(f x)^2) := by
  have hF := hf.differentiable (by norm_num)
  have h₁ (v z : ℂ) (hz : f z ≠ 0) : D v (fun w => (1/2:ℝ)*Real.log (f w)) z = (1/2)*(f z)⁻¹*D v f z := by
    have hd := (((hF z).hasFDerivAt.log hz).const_mul (1/2:ℝ)).fderiv
    rw [D,hd]; simp [D,mul_assoc]
  have h₂ (v : ℂ) : D v (D v (fun w => (1/2:ℝ)*Real.log (f w))) x =
      (f x*D v (D v f) x-(D v f x)^2)/(2*(f x)^2) := by
    have he : D v (fun w => (1/2:ℝ)*Real.log (f w)) =ᶠ[𝓝 x] (fun z => (1/2)*(f z)⁻¹*D v f z) :=
      (hf.continuous.continuousAt.eventually_ne h).mono fun z hz => h₁ v z hz
    have hs : ContDiff ℝ 1 (D v f) := (hf.fderiv_right (by norm_num : 1+1 ≤ (2:WithTop ℕ∞))).clm_apply contDiff_const
    have hInv := (hasDerivAt_inv h).comp_hasFDerivAt x (hF x).hasFDerivAt
    have hd := ((hInv.const_mul (1/2:ℝ)).mul ((hs.differentiable (by norm_num) x).hasFDerivAt)).fderiv
    change fderiv ℝ (fun z => (1/2:ℝ)*(f z)⁻¹*D v f z) x = _ at hd
    rw [D,he.fderiv_eq,hd]; simp [D]; field_simp; ring
  rw [lap_dirs (contDiffAt_const.mul (hf.contDiffAt.log h)),h₂,h₂,lap_dirs hf.contDiffAt]; ring

private def pair (p q : ℂ[X]) (x : ℂ) : ℝ := (conj (p.eval x)*q.eval x).re

private theorem evalSmooth (p : ℂ[X]) : ContDiff ℝ 2 (fun x : ℂ => p.eval x) := by
  have h : ContDiff ℂ 2 (fun x : ℂ => p.eval x) := by simpa using p.contDiff_aeval (𝕜 := ℂ) 2
  exact h.restrict_scalars ℝ

private theorem pairSmooth (p q : ℂ[X]) : ContDiff ℝ 2 (pair p q) :=
  Complex.reCLM.contDiff.comp (((Complex.conjCLE.contDiff.comp (evalSmooth p)).mul (evalSmooth q)))

private theorem Dpair (p q : ℂ[X]) (v x : ℂ) : D v (pair p q) x =
    (conj (p.derivative.eval x*v)*q.eval x+conj (p.eval x)*(q.derivative.eval x*v)).re := by
  have hp := (p.hasDerivAt x).hasFDerivAt.restrictScalars ℝ
  have hq := (q.hasDerivAt x).hasFDerivAt.restrictScalars ℝ
  have hd := Complex.reCLM.hasFDerivAt.comp x ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hp).mul hq)
  change (fderiv ℝ (pair p q) x) v = _
  rw [show fderiv ℝ (pair p q) x = _ from hd.fderiv]
  simp [mul_comm,mul_left_comm,add_comm]

private def weight (p : ℂ[X]) := pair p p

private theorem weight_eq (p : ℂ[X]) (x : ℂ) : weight p x = ‖p.eval x‖^2 := by
  simp [weight,pair,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re]

private theorem Dweight (p : ℂ[X]) (v x : ℂ) : D v (weight p) x = 2*pair p (C v*p.derivative) x := by
  rw [weight,Dpair]; simp [pair,Complex.mul_re,Complex.mul_im]; ring

private theorem lap_weight (p : ℂ[X]) (x : ℂ) : (Δ (weight p)) x = 4*‖p.derivative.eval x‖^2 := by
  have hD (v : ℂ) : D v (weight p) = (fun z => 2*pair p (C v*p.derivative) z) := funext (Dweight p v)
  have h₂ (v : ℂ) : D v (D v (weight p)) x = 2*D v (pair p (C v*p.derivative)) x := by
    rw [hD,D,fderiv_const_mul ((pairSmooth _ _).differentiable (by norm_num) x)]; simp [D]
  have hs : ContDiffAt ℝ 2 (weight p) x := (pairSmooth p p).contDiffAt
  rw [lap_dirs hs,h₂,h₂,Dpair,Dpair]
  simp [derivative_mul,Complex.mul_re,Complex.mul_im,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring

/-- Logarithmic Euclidean norm of a vector of three polynomial values. The
third coordinate may vanish identically. -/
def projectiveLog (a b c : ℂ[X]) (z : ℂ) := (1/2:ℝ)*Real.log (‖a.eval z‖^2+‖b.eval z‖^2+‖c.eval z‖^2)

private theorem gram_identity (a b c x y z : ℂ) :
    (‖a‖^2+‖b‖^2+‖c‖^2)*(‖x‖^2+‖y‖^2+‖z‖^2)-
      (conj a*x+conj b*y+conj c*z).re^2-(conj a*x+conj b*y+conj c*z).im^2 =
      ‖x*b-a*y‖^2+‖x*c-a*z‖^2+‖y*c-b*z‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]; ring

/-- Planar Laplacian of a polynomial projective norm in Wronskian coordinates.
Only a common zero of the three coordinates is excluded. -/
theorem laplacian_projectiveLog (a b c : ℂ[X]) (x : ℂ)
    (h : 0 < ‖a.eval x‖^2+‖b.eval x‖^2+‖c.eval x‖^2) :
    (Δ (projectiveLog a b c)) x = 2*(‖(polynomialWronskian a b).eval x‖^2+
      ‖(polynomialWronskian a c).eval x‖^2+‖(polynomialWronskian b c).eval x‖^2)/
      (‖a.eval x‖^2+‖b.eval x‖^2+‖c.eval x‖^2)^2 := by
  let S : ℂ → ℝ := weight a+weight b+weight c
  have he (y : ℂ) : S y = ‖a.eval y‖^2+‖b.eval y‖^2+‖c.eval y‖^2 := by simp [S,weight_eq]
  have hS : ContDiff ℝ 2 S := ((pairSmooth a a).add (pairSmooth b b)).add (pairSmooth c c)
  have hL : (Δ S) x = 4*(‖a.derivative.eval x‖^2+‖b.derivative.eval x‖^2+‖c.derivative.eval x‖^2) := by
    have hs (p : ℂ[X]) : ContDiffAt ℝ 2 (weight p) x := (pairSmooth p p).contDiffAt
    have hab : ContDiffAt ℝ 2 (weight a+weight b) x := (hs a).add (hs b)
    dsimp only [S]
    rw [hab.laplacian_add (hs c),(hs a).laplacian_add (hs b),lap_weight,lap_weight,lap_weight]; ring
  let d := conj (a.eval x)*a.derivative.eval x+conj (b.eval x)*b.derivative.eval x+conj (c.eval x)*c.derivative.eval x
  have hD (v : ℂ) : D v S x = 2*(d*v).re := by
    have hh (p : ℂ[X]) : DifferentiableAt ℝ (weight p) x := (pairSmooth p p).differentiable (by norm_num) x
    unfold D S
    rw [fderiv_add ((hh a).add (hh b)) (hh c),fderiv_add (hh a) (hh b)]
    simp only [ContinuousLinearMap.add_apply]
    change D v (weight a) x+D v (weight b) x+D v (weight c) x = _
    rw [Dweight,Dweight,Dweight]
    simp [pair,d,Complex.mul_re,Complex.mul_im]; ring
  have hU : projectiveLog a b c = (fun z => (1/2:ℝ)*Real.log (S z)) := funext fun z => by rw [he]; rfl
  rw [hU,lap_half_log hS (he x ▸ h.ne'),hL,hD,hD,he]
  simp only [mul_one,Complex.mul_I_re,neg_sq,polynomialWronskian,eval_sub,eval_mul]
  field_simp [h.ne']
  simp only [d,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]; ring

end ZeroEvolution
