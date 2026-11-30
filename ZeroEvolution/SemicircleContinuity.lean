/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SemicircleOrder

noncomputable section
open Filter Set Complex Metric MeasureTheory
open scoped Topology
namespace ZeroEvolution

/-- Reflect both coordinates into the closed first quadrant. -/
def foldedTarget (z : ℂ) : ℂ := ((|z.re|:ℝ):ℂ)+((|z.im|:ℝ):ℂ)*I

@[simp] theorem foldedTarget_re (z : ℂ) : (foldedTarget z).re = |z.re| := by simp [foldedTarget]
@[simp] theorem foldedTarget_im (z : ℂ) : (foldedTarget z).im = |z.im| := by simp [foldedTarget]

theorem semicirclePotential_fold {d : ℝ} (hd : 0 < d) (z : ℂ) :
    semicirclePotential d hd (foldedTarget z) = semicirclePotential d hd z := by
  by_cases hr : 0 ≤ z.re
  · by_cases hi : 0 ≤ z.im
    · rw [show foldedTarget z = z by apply Complex.ext <;> simp [abs_of_nonneg hr, abs_of_nonneg hi]]
    · rw [show foldedTarget z = star z by apply Complex.ext <;> simp [abs_of_nonneg hr, abs_of_neg (lt_of_not_ge hi)],
        semicirclePotential_conj]
  · by_cases hi : 0 ≤ z.im
    · rw [show foldedTarget z = -(star z) by apply Complex.ext <;> simp [abs_of_neg (lt_of_not_ge hr),abs_of_nonneg hi],
        semicirclePotential_neg,semicirclePotential_conj]
    · rw [show foldedTarget z = -z by apply Complex.ext <;> simp [abs_of_neg (lt_of_not_ge hr),abs_of_neg (lt_of_not_ge hi)],
        semicirclePotential_neg]

private theorem quadrant_height {d : ℝ} (hd : 0 < d) {w : ℂ} (hx : 0 ≤ w.re) (hy : 0 ≤ w.im) :
    upperLabel d w ≠ 0 ∧ semicirclePotential d hd w =
      Real.log ‖upperLabel d w‖ + d/2*((upperLabel d w)⁻¹^2).re := by
  rcases eq_or_lt_of_le hy with e|e
  · have eq : w = (w.re:ℂ) := by apply Complex.ext <;> simp [← e]
    rw [eq,semicirclePotential_real hd hx]
    obtain ⟨h₁,h₂⟩ := upperLabel_real_height hd hx
    exact ⟨h₁,h₂.symm⟩
  · obtain ⟨he,hp,hi⟩ := upperLabel_exterior hd hx e
    have hn : upperLabel d w ≠ 0 := fun h => by simp [h] at hi
    have H := semicirclePotential_exterior hd hp hi.ne'
    rw [he] at H
    exact ⟨hn,H⟩

theorem semicirclePotential_continuous {d : ℝ} (hd : 0 < d) : Continuous (semicirclePotential d hd) := by
  let p (z : ℂ) := upperLabel d (foldedTarget z)
  have hc : Continuous p := (upperLabel_continuous d).comp (by unfold foldedTarget; fun_prop)
  have H (z : ℂ) := quadrant_height hd (w := foldedTarget z) (by simp) (by simp)
  have he : semicirclePotential d hd = fun z => Real.log ‖p z‖+d/2*((p z)⁻¹^2).re := by
    funext z
    exact (semicirclePotential_fold hd z).symm.trans (H z).2
  rw [he]
  exact (hc.norm.log fun z => norm_ne_zero_iff.mpr (H z).1).add
    (continuous_const.mul (Complex.continuous_re.comp ((hc.inv₀ fun z => (H z).1).pow 2)))

theorem semicirclePotential_quadrant {d : ℝ} (hd : 0 < d) {w : ℂ} (hx : 0 ≤ w.re) (hy : 0 < w.im) :
    realStieltjes (semicircle d hd) w = (upperLabel d w)⁻¹ ∧
    0 ≤ ((upperLabel d w)⁻¹).re ∧ ((upperLabel d w)⁻¹).im < 0 := by
  obtain ⟨he,hp,hi⟩ := upperLabel_exterior hd hx hy
  let p := upperLabel d w
  have hn : p ≠ 0 := fun h => by change 0 < p.im at hi; simp [h] at hi
  have hpos := Complex.normSq_pos.mpr hn
  have hr : w.re = (1+d/p.normSq)*p.re := by
    calc w.re = (joukowski d p).re := (congrArg Complex.re he).symm
         _ = _ := by simp [joukowski,div_eq_mul_inv,Complex.mul_re,Complex.inv_re]; ring
  have hpr : 0 ≤ p.re := nonneg_of_mul_nonneg_right (hr ▸ hx) (by positivity : 0 < 1+d/p.normSq)
  have H := semicircle_transform_exterior hd hp hi.ne'
  rw [he] at H
  refine ⟨H,?_,?_⟩
  · exact (Complex.inv_re p) ▸ div_nonneg hpr hpos.le
  · exact (Complex.inv_im p) ▸ div_neg_of_neg_of_pos (neg_lt_zero.mpr hi) hpos

private theorem semicircle_line_deriv {d : ℝ} (hd : 0 < d) {w v : ℂ} (hw : w.im ≠ 0) :
    HasDerivAt (fun t : ℝ => semicirclePotential d hd (w+(t:ℂ)*v))
      (realStieltjes (semicircle d hd) w*v).re 0 := by
  have hz : (fun t : ℝ => w+(t:ℂ)*v) 0 = w := by simp
  have hD : HasDerivAt (semicircleComplexLog d hd) (realStieltjes (semicircle d hd) w) (w+id 0*v) := by
    simpa using semicircleComplexLog_hasDerivAt hd hw
  have H := hD.comp (0:ℂ) (((hasDerivAt_id (0:ℂ)).mul_const v).const_add w)
  have HH := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 H.comp_ofReal
  apply (by simpa [Function.comp_def] using HH :
    HasDerivAt (fun t : ℝ => (semicircleComplexLog d hd (w+(t:ℂ)*v)).re)
      (realStieltjes (semicircle d hd) w*v).re 0).congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => (w+(t:ℂ)*v).im) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (by simpa using hw : (w+((0:ℝ):ℂ)*v).im ≠ 0)] with t ht
  exact (semicircleComplexLog_re hd ht).symm

end ZeroEvolution
