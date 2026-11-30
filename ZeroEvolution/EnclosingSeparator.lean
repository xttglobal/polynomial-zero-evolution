/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SeparatorTiles

noncomputable section
open Set Filter Complex Real Metric
open scoped Topology
namespace ZeroEvolution

def EnclosingLoop.positiveDilate (C : EnclosingLoop 0) {r : ℝ} (hr : 0 < r) : EnclosingLoop 0 where
  path t := (r:ℂ)*C.path t
  smooth := contDiff_const.mul C.smooth
  periodic := fun t => congrArg (fun z : ℂ => (r:ℂ)*z) (C.periodic t)
  simple := fun x hx y hy h => C.simple hx hy (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h)
  angle := C.angle
  angle_cont := C.angle_cont
  wind := C.wind
  avoids t := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (by simpa using C.avoids t)
  re_eq t := by
    have H := C.re_eq t
    simp only [ofReal_zero,zero_add,sub_zero] at H ⊢
    rw [Complex.re_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,H]
    ring
  im_eq t := by
    have H := C.im_eq t
    simp only [ofReal_zero,sub_zero] at H ⊢
    rw [Complex.im_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,H]
    ring

/-- Two disjoint closed obstacles, with a compact first obstacle containing
the pole, admit a smooth positively oriented simple loop about the pole
which misses both. -/
theorem exists_enclosing_separator {K F : Set ℂ} (hK : IsCompact K) (hF : IsClosed F)
    (hsep : Disjoint K F) {w : ℂ} (hw : w ∈ K) :
    ∃ C : EnclosingLoop 0, ∀ t, w+C.path t ∉ K ∪ F := by
  obtain ⟨δ,hδ,havoid⟩ := hK.exists_thickening_subset_open hF.isOpen_compl (disjoint_left.mp hsep)
  let r := δ/4
  have hr : 0 < r := by dsimp [r]; positivity
  let p := SeparatorGrid.center (0 : SeparatorGrid.Vertex)
  let e : ℂ ≃ₜ ℂ := ((Homeomorph.addRight (-p)).trans
    (Homeomorph.mulLeft₀ (r:ℂ) (Complex.ofReal_ne_zero.mpr hr.ne'))).trans (Homeomorph.addRight w)
  have eq (z : ℂ) : e z = (r:ℂ)*(z-p)+w := rfl
  have sep (u : SeparatorGrid.Vertex) (h : (SeparatorGrid.tile u ∩ (e ⁻¹' K)).Nonempty) :
      Disjoint (SeparatorGrid.tile u) (e ⁻¹' F) := by
    obtain ⟨x,hx,hKx⟩ := h
    apply Set.disjoint_left.mpr
    intro y hy hFy
    apply havoid _ hFy
    apply mem_thickening_iff.mpr ⟨e x,hKx,?_⟩
    rw [eq,eq,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,sub_sub_sub_cancel_right,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have H := mul_le_mul_of_nonneg_left (SeparatorGrid.tile_diameter u hy hx) hr.le
    rw [dist_eq_norm] at H
    dsimp [r] at H ⊢
    linarith
  obtain ⟨C,hC⟩ := SeparatorGrid.separate_unit_mesh (F := e ⁻¹' F) (e.isCompact_preimage.mpr hK)
    (show p ∈ e ⁻¹' K by change e p ∈ K; simpa [eq] using hw) sep
  refine ⟨C.positiveDilate hr,fun t => ?_⟩
  have h := hC t
  change ¬(e (p+C.path t) ∈ K ∨ e (p+C.path t) ∈ F) at h
  have he : e (p+C.path t) = w+(C.positiveDilate hr).path t := by
    change e (p+C.path t) = w+(r:ℂ)*C.path t
    rw [eq]; ring
  rwa [he] at h

end ZeroEvolution
