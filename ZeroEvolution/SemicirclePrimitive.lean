/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HermiteSemicircle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section
open MeasureTheory Filter Complex Metric Set
open scoped Topology
namespace ZeroEvolution

/-- Spectral coordinate in the exterior of the semicircle band. -/
def joukowski (d : ℝ) (p : ℂ) := p + (d:ℂ)/p

theorem joukowski_im (d : ℝ) (p : ℂ) :
    (joukowski d p).im = (1-d/p.normSq)*p.im := by
  simp [joukowski, div_eq_mul_inv, Complex.inv_im]
  ring

theorem exterior_im {d : ℝ} (hd : 0 < d) {p : ℂ} (hp : Real.sqrt d < ‖p‖) (hi : p.im ≠ 0) :
    (joukowski d p).im ≠ 0 := by
  have h : d < p.normSq := by
    rw [← Complex.sq_norm]
    nlinarith [Real.sq_sqrt hd.le, mul_pos (sub_pos.mpr hp) (by positivity :
      0 < ‖p‖+Real.sqrt d)]
  rw [joukowski_im]
  exact mul_ne_zero (sub_pos.mpr ((div_lt_one (hd.trans h)).mpr h)).ne' hi

theorem semicircle_transform_exterior {d : ℝ} (hd : 0 < d) {p : ℂ}
    (hp : Real.sqrt d < ‖p‖) (hi : p.im ≠ 0) :
    realStieltjes (semicircle d hd) (joukowski d p) = p⁻¹ := by
  have hz := exterior_im hd hp hi
  apply stieltjesBranch_unique hd.le hz ((semicircle_transform hd).2 _ hz)
  have hp' : p ≠ 0 := norm_ne_zero_iff.mp ((Real.sqrt_nonneg d).trans_lt hp).ne'
  have h : d < p.normSq := by
    rw [← Complex.sq_norm]
    nlinarith [Real.sq_sqrt hd.le, mul_pos (sub_pos.mpr hp) (by positivity :
      0 < ‖p‖+Real.sqrt d)]
  constructor
  · unfold joukowski
    field_simp
    ring
  · rw [joukowski_im, Complex.inv_im]
    have hs : 0 ≤ (1-d/p.normSq) := sub_nonneg.mpr ((div_le_one (hd.trans h)).mpr h.le)
    have he : (1-d/p.normSq)*p.im*(-p.im/p.normSq) =
        -((1-d/p.normSq)*p.im^2/p.normSq) := by ring
    rw [he]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hs (sq_nonneg _)) (normSq_nonneg _))

/-- A holomorphic primitive of the semicircle transform on each open half-plane. -/
def semicircleComplexLog (d : ℝ) (hd : 0 < d) (w : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.log (w-t) ∂(semicircle d hd : Measure ℝ)

theorem complexLog_integrable {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : w.im ≠ 0) :
    Integrable (fun t : ℝ => Complex.log (w-t)) (semicircle d hd : Measure ℝ) := by
  let μ := (semicircle d hd : Measure ℝ)
  have hh : ∀ᵐ t ∂μ, t ∈ closedBall (0:ℝ) (2*Real.sqrt d) := by
    simpa [mem_closedBall, Real.dist_eq] using semicircle_support hd
  have hc : Continuous (fun t : ℝ => Complex.log (w-t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hs : w-(t:ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simpa using hw))
    have ht : ContinuousAt (fun t : ℝ => w-(t:ℂ)) t := by fun_prop
    exact (Complex.hasDerivAt_log hs).continuousAt.comp (f := fun t : ℝ => w-(t:ℂ)) ht
  have h' := hc.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall (0:ℝ) (2*Real.sqrt d))
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hh] using h'

theorem semicircleComplexLog_re {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : w.im ≠ 0) :
    (semicircleComplexLog d hd w).re = semicirclePotential d hd w := by
  have h := integral_re (complexLog_integrable hd hw)
  simpa [semicircleComplexLog, semicirclePotential, Complex.log_re] using h.symm

theorem semicircleComplexLog_hasDerivAt {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : w.im ≠ 0) :
    HasDerivAt (semicircleComplexLog d hd) (realStieltjes (semicircle d hd) w) w := by
  let δ := |w.im|/2
  have hδ : 0 < δ := half_pos (abs_pos.mpr hw)
  let S := {z : ℂ | δ < |z.im|}
  have hS : S ∈ 𝓝 w := ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_const_lt
    (by dsimp [δ]; linarith [abs_pos.mpr hw]))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z (t:ℝ) => Complex.log (z-t))
    (F' := fun z t => (z-t)⁻¹) (bound := fun _ => δ⁻¹) hS _ (complexLog_integrable hd hw) _ _
    (integrable_const _) _).2
  · exact .of_forall fun z => (Complex.measurable_log.comp (measurable_const.sub Complex.continuous_ofReal.measurable)).aestronglyMeasurable
  · fun_prop
  · exact .of_forall fun t z hz => by
      rw [norm_inv]
      exact inv_anti₀ hδ ((show δ < |z.im| from hz).le.trans (by simpa using Complex.abs_im_le_norm (z-(t:ℂ))))
  · exact .of_forall fun t z hz => by
      have hi : (z-(t:ℂ)).im ≠ 0 := by simpa using (abs_pos.mp (hδ.trans hz))
      simpa [one_div, Function.comp_def] using ((hasDerivAt_id z).sub_const (t:ℂ)).clog (mem_slitPlane_iff.mpr (Or.inr hi))

/-- The explicit primitive differs from the log potential by a locally
constant term in the exterior coordinate. -/
theorem exterior_primitive_deriv {d : ℝ} (hd : 0 < d) {p : ℂ}
    (hp : Real.sqrt d < ‖p‖) (hi : p.im ≠ 0) :
    HasDerivAt (fun q => semicircleComplexLog d hd (joukowski d q) -
      Complex.log q - (d:ℂ)/2*q⁻¹^2) 0 p := by
  have hn : p ≠ 0 := norm_ne_zero_iff.mp ((Real.sqrt_nonneg d).trans_lt hp).ne'
  have h₁ := semicircleComplexLog_hasDerivAt hd (exterior_im hd hp hi)
  rw [semicircle_transform_exterior hd hp hi] at h₁
  have hj : HasDerivAt (joukowski d) (1-(d:ℂ)/p^2) p := by
    have h := (hasDerivAt_id p).add ((hasDerivAt_const p (d:ℂ)).div (hasDerivAt_id p) hn)
    apply h.congr_deriv
    simp [neg_div, sub_eq_add_neg]
  have h := (((h₁.comp p hj).sub (Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inr hi)))).sub
    ((((hasDerivAt_id p).inv hn).pow 2).const_mul ((d:ℂ)/2)))
  apply h.congr_deriv
  simp only [Pi.inv_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one]
  field_simp
  ring

end ZeroEvolution
