/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

noncomputable section

open MeasureTheory InnerProductSpace
open scoped Laplacian

namespace ZeroEvolution

/-- A smooth approximation to the planar logarithmic pole. -/
def smoothLog (ε : ℝ) (z : ℂ) : ℝ := (1/2 : ℝ) * Real.log (ε^2 + ‖z‖^2)

private def den (ε : ℝ) (z : ℂ) := ε^2 + (z.re*z.re + z.im*z.im)

private theorem den_eq (ε : ℝ) (z : ℂ) : den ε z = ε^2 + ‖z‖^2 := by
  simp only [den, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private theorem den_pos {ε : ℝ} (hε : 0 < ε) (z : ℂ) : 0 < den ε z := by
  rw [den_eq]; positivity

theorem contDiff_smoothLog {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (smoothLog ε) := by
  change ContDiff ℝ 2 (fun z : ℂ ↦ (1/2 : ℝ) * Real.log (ε^2 + ‖z‖^2))
  simp_rw [← den_eq]
  have hr : ContDiff ℝ 2 (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ 2 (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  have hd : ContDiff ℝ 2 (den ε) := contDiff_const.add ((hr.mul hr).add (hi.mul hi))
  exact contDiff_const.mul (hd.log fun z ↦ (den_pos hε z).ne')

private def D (v : ℂ) (f : ℂ → ℝ) (z : ℂ) := fderiv ℝ f z v

private theorem D_contDiff {f : ℂ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n+1 : ℕ) f) (v : ℂ) :
    ContDiff ℝ n (D v f) := by
  exact (hf.fderiv_right (m := n) (by simp)).clm_apply contDiff_const

private theorem lap_eq (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) (z : ℂ) :
    (Δ f) z = D 1 (D 1 f) z + D Complex.I (D Complex.I f) z := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd := (hc.differentiable (by norm_num)) z
  have h (v : ℂ) : D v (D v f) z = fderiv ℝ (fderiv ℝ f) z v v := by
    unfold D
    rw [fderiv_clm_apply (u := fun _ ↦ v) hd (differentiableAt_const _)]
    simp
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, h]

theorem continuous_test_laplacian {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (Δ ψ) := by
  have h (v : ℂ) := (D_contDiff (n := 0) (D_contDiff (n := 1) hψ v) v).continuous
  rw [show (Δ ψ) = D 1 (D 1 ψ) + D Complex.I (D Complex.I ψ) from funext (lap_eq _ hψ)]
  exact (h 1).add (h Complex.I)

theorem compactSupport_test_laplacian {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hK : HasCompactSupport ψ) : HasCompactSupport (Δ ψ) := by
  rw [show (Δ ψ) = D 1 (D 1 ψ) + D Complex.I (D Complex.I ψ) from funext (lap_eq _ hψ)]
  exact ((hK.fderiv_apply ℝ 1).fderiv_apply ℝ 1).add
    ((hK.fderiv_apply ℝ Complex.I).fderiv_apply ℝ Complex.I)

private def dot (v z : ℂ) := z.re*v.re + z.im*v.im

private theorem D_smoothLog {ε : ℝ} (hε : 0 < ε) (v : ℂ) :
    D v (smoothLog ε) = fun z ↦ dot v z / den ε z := by
  funext z
  have hR := (Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.reCLM.hasFDerivAt (x := z))
  have hI := (Complex.imCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z))
  have hd := (hR.add hI).const_add (ε^2)
  have hl := (hd.log ((den_pos hε z).ne')).const_mul (1/2 : ℝ)
  change HasFDerivAt (fun x : ℂ ↦ (1/2 : ℝ) * Real.log (den ε x)) _ z at hl
  have hh : smoothLog ε = fun x : ℂ ↦ (1/2 : ℝ) * Real.log (den ε x) := by
    funext x; rw [smoothLog, den_eq]
  rw [D, hh, hl.fderiv]
  simp [dot, den, div_eq_mul_inv]
  ring

private theorem D_twice {ε : ℝ} (hε : 0 < ε) (v z : ℂ) :
    D v (D v (smoothLog ε)) z =
      ((v.re^2 + v.im^2)*den ε z - 2*(dot v z)^2) / (den ε z)^2 := by
  have hR := (Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.reCLM.hasFDerivAt (x := z))
  have hI := (Complex.imCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z))
  have hN := ((Complex.reCLM.hasFDerivAt (x := z)).mul_const v.re).add
    ((Complex.imCLM.hasFDerivAt (x := z)).mul_const v.im)
  have hi := (hasDerivAt_inv (den_pos hε z).ne').comp_hasFDerivAt z ((hR.add hI).const_add (ε^2))
  have hh := hN.mul hi
  change HasFDerivAt (fun x : ℂ ↦ dot v x * (den ε x)⁻¹) _ z at hh
  rw [D_smoothLog hε, D]
  simp_rw [div_eq_mul_inv (dot v _) (den ε _)]
  rw [hh.fderiv]
  simp [dot, den, div_eq_mul_inv]
  have hd : ε^2 + (z.re*z.re + z.im*z.im) ≠ 0 := (den_pos hε z).ne'
  field_simp [hd]
  ring

/-- Pointwise planar Laplacian of the smoothed logarithm. -/
theorem laplacian_smoothLog {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    (Δ (smoothLog ε)) z = 2*ε^2/(ε^2 + ‖z‖^2)^2 := by
  rw [lap_eq _ (contDiff_smoothLog hε), D_twice hε, D_twice hε, ← den_eq ε z]
  simp [dot]
  field_simp [(den_pos hε z).ne']
  unfold den
  ring

private theorem compact_integral {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hK : HasCompactSupport g) : Integrable (fun z ↦ f z * g z) :=
  (hf.mul hg).integrable_of_hasCompactSupport (hK.mul_left (f := f))

private theorem ibp {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hK : HasCompactSupport g) (v : ℂ) :
    (∫ z, f z * D v g z) = -(∫ z, D v f z * g z) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact compact_integral (D_contDiff (n := 0) hf v).continuous hg.continuous hK
  · exact compact_integral hf.continuous (D_contDiff (n := 0) hg v).continuous (hK.fderiv_apply _ v)
  · exact compact_integral hf.continuous hg.continuous hK
  · exact fun z _ ↦ hf.differentiable (by norm_num) z
  · exact fun z _ ↦ hg.differentiable (by norm_num) z

/-- Green's symmetry on the entire plane for a compactly supported test function. -/
theorem integral_mul_laplacian {f ψ : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hψ : ContDiff ℝ 2 ψ)
    (hK : HasCompactSupport ψ) : (∫ z, f z * (Δ ψ) z) = ∫ z, ψ z * (Δ f) z := by
  have adj (v : ℂ) : (∫ z, f z * D v (D v ψ) z) = ∫ z, D v (D v f) z * ψ z := by
    rw [ibp (hf.of_le (by norm_num)) (D_contDiff (n := 1) hψ v) (hK.fderiv_apply _ v),
      ibp (D_contDiff (n := 1) hf v) (hψ.of_le (by norm_num)) hK, neg_neg]
  have cont {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (v : ℂ) : Continuous (D v (D v g)) :=
    (D_contDiff (n := 0) (D_contDiff (n := 1) hg v) v).continuous
  have il (v : ℂ) := compact_integral hf.continuous (cont hψ v) ((hK.fderiv_apply ℝ v).fderiv_apply ℝ v)
  have ir (v : ℂ) := compact_integral (cont hf v) hψ.continuous hK
  simp_rw [lap_eq _ hψ, mul_add]
  rw [integral_add (il 1) (il _), adj, adj, ← integral_add (ir 1) (ir _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [lap_eq _ hf]
  ring

theorem integral_smoothLog_laplacian {ε : ℝ} (hε : 0 < ε) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hK : HasCompactSupport ψ) :
    (∫ z : ℂ, smoothLog ε z * (Δ ψ) z) = ∫ z, ψ z * (2*ε^2/(ε^2+‖z‖^2)^2) := by
  simpa only [← laplacian_smoothLog hε] using integral_mul_laplacian (contDiff_smoothLog hε) hψ hK

theorem integral_test_laplacian_eq_zero {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hK : HasCompactSupport ψ) : (∫ z : ℂ, (Δ ψ) z) = 0 := by
  simpa using integral_mul_laplacian (f := fun _ : ℂ ↦ (1:ℝ)) contDiff_const hψ hK

end ZeroEvolution
