/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.PathBarrier
import ZeroEvolution.HeatTransferCrossing
import ZeroEvolution.HeatTransferPhase

noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace ZeroEvolution

def HeatContour.translate (γ : HeatContour) (w : ℂ) : HeatContour where
  path t := w+γ.path t
  continuous_path := continuous_const.add γ.continuous_path
  smooth_pieces := by
    obtain ⟨S,hS⟩ := γ.smooth_pieces
    exact ⟨S,fun a b hd => contDiffOn_const.add (hS a b hd)⟩
  lower_tail := by
    obtain ⟨c,hc⟩ := γ.lower_tail
    exact ⟨w+c,hc.mono (fun t ht => by rw [ht,add_assoc])⟩
  upper_tail := by
    obtain ⟨c,hc⟩ := γ.upper_tail
    exact ⟨w+c,hc.mono (fun t ht => by rw [ht,add_assoc])⟩

theorem contourBarrier_translate (U : ℂ → EReal) (w : ℂ) :
    contourBarrier (fun z => U (w+z)) = contourBarrier U := by
  unfold contourBarrier
  apply le_antisymm
  · apply le_iInf
    intro γ
    apply (iInf_le _ (γ.translate (-w))).trans
    simp [HeatContour.translate]
  · exact le_iInf fun γ => iInf_le _ (γ.translate w)

private def splicedVertical (γ : ℝ → ℂ) (a b s : ℝ) : ℂ :=
  if s ≤ -b then γ b+((s+b):ℝ)*I else if s ≤ -a then γ (-s) else γ a+((s+a):ℝ)*I

private theorem splicedVertical_left {γ : ℝ → ℂ} {a b s : ℝ} (hs : s ≤ -b) :
    splicedVertical γ a b s = γ b+((s+b):ℝ)*I := if_pos hs

private theorem splicedVertical_middle {γ : ℝ → ℂ} {a b s : ℝ} (hs : s ∈ Icc (-b) (-a)) :
    splicedVertical γ a b s = γ (-s) := by
  rcases hs.1.eq_or_lt with h|h
  · simp [splicedVertical,← h]
  · simp [splicedVertical,h.not_ge,hs.2]

private theorem splicedVertical_right {γ : ℝ → ℂ} {a b s : ℝ} (hab : a < b) (hs : -a ≤ s) :
    splicedVertical γ a b s = γ a+((s+a):ℝ)*I := by
  have h : ¬ s ≤ -b := by linarith
  rcases hs.eq_or_lt with h'|h'
  · simp [splicedVertical,← h',hab.not_ge]
  · simp [splicedVertical,h,h'.not_ge]

private theorem no_sides {a b c : ℝ} (h : c ∉ Ioo a b) : b ≤ c ∨ c ≤ a := by
  by_cases hc : c ≤ a
  · exact Or.inr hc
  · exact Or.inl (le_of_not_gt fun h' => h ⟨lt_of_not_ge hc,h'⟩)

/-- Reverse a smooth upper-to-lower disk arc and append two outward vertical
tails. The result is C∞ on closed pieces, including each finite endpoint. -/
def verticalExtension {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) {a b : ℝ} (hab : a < b) : HeatContour where
  path := splicedVertical γ a b
  continuous_path := by
    unfold splicedVertical
    have hi : Continuous (fun s : ℝ => if s ≤ -a then γ (-s) else γ a+((s+a):ℝ)*I) := by
      apply continuous_if_le continuous_id continuous_const (hγ.continuous.comp continuous_neg).continuousOn
        (show Continuous (fun s : ℝ => γ a+((s+a):ℝ)*I) by fun_prop).continuousOn
      intro s hs
      change s = -a at hs
      simp [hs]
    apply continuous_if_le continuous_id continuous_const
      (show Continuous (fun s : ℝ => γ b+((s+b):ℝ)*I) by fun_prop).continuousOn hi.continuousOn
    intro s hs
    change s = -b at hs
    simp [hs, neg_le_neg hab.le]
  smooth_pieces := by
    refine ⟨{-a,-b},fun l u hd => ?_⟩
    have hb : -b ∉ Ioo l u := fun h => Set.disjoint_left.mp hd h (by simp)
    have ha : -a ∉ Ioo l u := fun h => Set.disjoint_left.mp hd h (by simp)
    rcases no_sides hb with hu|hl
    · apply (show ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => γ b+((y+b):ℝ)*I) from contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_id.add contDiff_const)).mul contDiff_const)).contDiffOn.congr
      exact fun y hy => splicedVertical_left (hy.2.trans hu)
    · rcases no_sides ha with hu|hl'
      · apply (hγ.comp contDiff_neg).contDiffOn.congr
        exact fun y hy => splicedVertical_middle ⟨hl.trans hy.1,hy.2.trans hu⟩
      · apply (show ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => γ a+((y+a):ℝ)*I) from contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_id.add contDiff_const)).mul contDiff_const)).contDiffOn.congr
        exact fun y hy => splicedVertical_right hab (hl'.trans hy.1)
  lower_tail := by
    refine ⟨γ b+b*I,?_⟩
    filter_upwards [eventually_le_atBot (-b)] with y hy
    rw [splicedVertical_left hy,Complex.ofReal_add]
    ring
  upper_tail := by
    refine ⟨γ a+a*I,?_⟩
    filter_upwards [eventually_ge_atTop (-a)] with y hy
    rw [splicedVertical_right hab hy,Complex.ofReal_add]
    ring

/-- The loss budget along an outward vertical tail, including the radius
growth of the logarithmic mean. -/
theorem vertical_quadratic_drop {p : ℂ} {s R h : ℝ} (hp : ‖p‖ = R) (hR : 0 < R)
    (hh : 0 < h) (hRh : 2*h ≤ R^2) (hs : 0 ≤ p.im*s) :
    R ≤ ‖p+s*I‖ ∧
    Real.log (‖p+s*I‖/R)+((p+s*I)^2).re/(2*h) ≤ (p^2).re/(2*h) := by
  let z := p+(s:ℂ)*I
  have hz : ‖z‖^2 = R^2+2*p.im*s+s^2 := by
    rw [← hp, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    dsimp [z]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have hnorm : R ≤ ‖z‖ := by nlinarith [norm_nonneg z,sq_nonneg s]
  refine ⟨hnorm,?_⟩
  have hq : (z^2).re = (p^2).re - (‖z‖^2-R^2) := by
    rw [hz]
    simp only [z, sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  change Real.log (‖z‖/R) + (z^2).re/(2*h) ≤ _
  rw [hq]
  have h₀ := heat_radial_extension ((one_le_div hR).mpr hnorm)
    ((one_le_div (by positivity : 0 < 2*h)).mpr hRh)
  have he : (R^2/(2*h))*((‖z‖/R)^2-1) = (‖z‖^2-R^2)/(2*h)  := by field_simp <;> ring
  rw [he] at h₀
  rw [sub_div]
  linarith

/-- Convert a low disk-crossing arc into a low heat contour. EReal
values allow the input potential to take minus infinity. The radial ordering
is needed only along the circle and its exterior. -/
theorem arc_to_heat_barrier {U : ℂ → EReal} {J : ℝ → ℝ} {h R ε c : ℝ}
    (hh : 0 < h) (hR : 0 < R) (hRh : 2*h ≤ R^2) (hε : 0 ≤ ε)
    (upper : ∀ z : ℂ, R ≤ ‖z‖ → U z ≤ ((J ‖z‖+ε : ℝ):EReal))
    (lower : ∀ z : ℂ, ‖z‖ = R → ((J R-ε : ℝ):EReal) ≤ U z)
    (inc : ∀ s : ℝ, R ≤ s → J s ≤ J R + Real.log (s/R))
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) {a b : ℝ} (hab : a < b)
    (ha : ‖γ a‖ = R ∧ 0 < (γ a).im) (hb : ‖γ b‖ = R ∧ (γ b).im < 0)
    (harc : ∀ t ∈ Icc a b, U (γ t) + (((γ t)^2).re/(2*h):ℝ) ≤ (c:EReal)) :
    contourBarrier (fun z => U z + ((z^2).re/(2*h):ℝ)) ≤ ((c+2*ε:ℝ):EReal) := by
  let Q (z : ℂ) := (z^2).re/(2*h)
  have tail (p : ℂ) (s : ℝ) (hp : ‖p‖=R) (hs : 0 ≤ p.im*s)
      (hc : U p + (Q p: EReal) ≤ (c:EReal)) :
      U (p+s*I) + (Q (p+s*I):EReal) ≤ ((c+2*ε:ℝ):EReal) := by
    have hd := vertical_quadratic_drop hp hR hh hRh hs
    have hup := upper (p+s*I) hd.1
    have hlo := add_le_add (lower p hp) (le_refl (Q p:EReal))
    have hpc : J R-ε+Q p ≤ c := EReal.coe_le_coe_iff.mp (by
      rw [EReal.coe_add]; exact hlo.trans hc)
    apply (add_le_add hup (le_refl (Q (p+s*I):EReal))).trans
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp [Q] at *
    linarith [inc _ hd.1, hd.2]
  refine (iInf_le _ (verticalExtension hγ hab)).trans (iSup_le fun y => ?_)
  change U (splicedVertical γ a b y) + (Q (splicedVertical γ a b y):EReal) ≤ _
  by_cases hleft : y ≤ -b
  · rw [splicedVertical_left hleft]
    exact tail (γ b) (y+b) hb.1 (mul_nonneg_of_nonpos_of_nonpos hb.2.le (by linarith))
      (harc _ ⟨hab.le,le_rfl⟩)
  · by_cases hmid : y ≤ -a
    · rw [splicedVertical_middle ⟨(le_of_not_ge hleft),hmid⟩]
      exact (harc (-y) ⟨by linarith,by linarith⟩).trans (EReal.coe_le_coe_iff.mpr (by linarith))
    · rw [splicedVertical_right hab (le_of_not_ge hmid)]
      exact tail (γ a) (y+a) ha.1 (mul_nonneg ha.2.le (by linarith))
        (harc _ ⟨le_rfl,hab.le⟩)

end ZeroEvolution
