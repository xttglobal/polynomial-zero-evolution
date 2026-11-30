/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CharacteristicPotential
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
open Filter Complex Set
open scoped Topology NNReal
namespace ZeroEvolution

/-- Parametrized heat contours. A finite set of break points allows corners.
The affine parametrization on each vertical tail does not affect the height. -/
structure HeatContour where
  path : ℝ → ℂ
  continuous_path : Continuous path
  smooth_pieces : ∃ breaks : Finset ℝ, ∀ a b : ℝ, Disjoint (Ioo a b) (↑breaks : Set ℝ) →
    ContDiffOn ℝ (⊤ : ℕ∞) path (Icc a b)
  lower_tail : ∃ c : ℂ, ∀ᶠ y : ℝ in atBot, path y = c + y*I
  upper_tail : ∃ c : ℂ, ∀ᶠ y : ℝ in atTop, path y = c + y*I

def verticalContour (p : ℂ) : HeatContour where
  path y := p + y*I
  continuous_path := by fun_prop
  smooth_pieces := ⟨∅, fun _ _ _ => (show ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => p + y*I) from contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffOn⟩
  lower_tail := ⟨p, .of_forall fun _ => rfl⟩
  upper_tail := ⟨p, .of_forall fun _ => rfl⟩

theorem HeatContour.crosses_horizontal (γ : HeatContour) (p : ℂ) :
    ∃ y : ℝ, ∃ x : ℝ, γ.path y = p+x := by
  obtain ⟨a,ha⟩ := γ.lower_tail
  obtain ⟨b,hb⟩ := γ.upper_tail
  obtain ⟨u,hu,hu'⟩ := (ha.and (eventually_le_atBot (p.im-a.im))).exists
  obtain ⟨v,hv,hv'⟩ := (hb.and (eventually_ge_atTop (p.im-b.im))).exists
  have hm (c : ℂ) (y : ℝ) : (c+y*I).im = c.im+y := by simp
  obtain ⟨y,hy⟩ := intermediate_value_univ u v (continuous_im.comp γ.continuous_path)
    (show p.im ∈ Icc ((γ.path u).im) ((γ.path v).im) by rw [hu,hv,hm,hm]; constructor <;> linarith)
  refine ⟨y, (γ.path y).re - p.re, ?_⟩
  apply Complex.ext
  · simp
  · simpa using hy

def contourBarrier (phase : ℂ → EReal) : EReal :=
  ⨅ γ : HeatContour, ⨆ y : ℝ, phase (γ.path y)

/-- Identification of the path infimum at a short-time characteristic, from
the Lipschitz gradient alone. -/
theorem characteristic_barrier {L : ℝ≥0} {m : ℂ → ℂ} {U : ℂ → ℝ}
    (hm : LipschitzWith L m) (hU : ∀ p, HasFDerivAt U (realDifferential (m p)) p)
    {h : ℝ} (hh : 0 < h) (ht : h*L < 1) (p : ℂ) :
    contourBarrier (fun z => (heatPhase U h (p+h*m p) z : EReal)) =
      ((U p + (h*(m p)^2).re/2 : ℝ) : EReal) := by
  let w : ℂ := p+h*m p
  have hgap : 0 ≤ 1/h-L := sub_nonneg.mpr ((le_div_iff₀ hh).2 (by nlinarith))
  have he : heatPhase U h w p = U p + (h*(m p)^2).re/2 := by
    unfold heatPhase w
    rw [show p-(p+(h:ℂ)*m p) = -(h*m p) by ring]
    simp only [neg_sq, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    field_simp
  rw [← he]
  apply le_antisymm
  · apply iInf_le_of_le (verticalContour p)
    apply iSup_le
    intro y
    apply EReal.coe_le_coe_iff.mpr
    exact (saddle_estimates hm hU hh p y).2.trans (sub_le_self _ (by positivity))
  · apply le_iInf
    intro γ
    obtain ⟨y,x,hy⟩ := γ.crosses_horizontal p
    apply le_iSup_of_le y
    rw [hy]
    apply EReal.coe_le_coe_iff.mpr
    exact (le_add_of_nonneg_right (by positivity)).trans (saddle_estimates hm hU hh p x).1

end ZeroEvolution
