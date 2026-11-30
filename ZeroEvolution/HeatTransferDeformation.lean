/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.PathBarrier
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open MeasureTheory Set Complex Filter
open scoped Topology
namespace ZeroEvolution

private theorem concatenate_closed_pieces (P : ℝ → ℝ → Prop)
    (join : ∀ a b c, a ≤ b → b ≤ c → P a b → P b c → P a c)
    (S : Finset ℝ) : ∀ a b, a ≤ b →
      (∀ l u, a ≤ l → u ≤ b → l ≤ u → Disjoint (Ioo l u) (↑S : Set ℝ) → P l u) → P a b := by
  induction S using Finset.induction_on with
  | empty => exact fun a b hab h => h _ _ le_rfl le_rfl hab (by simp)
  | @insert x S hx ih =>
    intro a b hab h
    have edge {l u : ℝ} (hl : a ≤ l) (hu : u ≤ b) (hl' : l ≤ u) (hcut : x ∉ Ioo l u)
        (hd : Disjoint (Ioo l u) (↑S : Set ℝ)) : P l u := by
      apply h _ _ hl hu hl'
      rw [Finset.coe_insert,Set.disjoint_left]
      intro t ht hmem
      rcases hmem with rfl|hm
      · exact hcut ht
      · exact Set.disjoint_left.mp hd ht hm
    by_cases hmem : x ∈ Ioo a b
    · apply join a x b hmem.1.le hmem.2.le
      · apply ih a x hmem.1.le
        exact fun l u hl hu h _hd => edge hl (hu.trans hmem.2.le) h (fun hx => hu.not_gt hx.2) _hd
      · apply ih x b hmem.2.le
        exact fun l u hl hu h _hd => edge (hmem.1.le.trans hl) hu h (fun hx => hl.not_gt hx.1) _hd
    · apply ih a b hab
      exact fun l u hl hu h _hd => edge hl hu h (fun hx => hmem ⟨hl.trans_lt hx.1,hx.2.trans_le hu⟩) _hd

/-- The fundamental theorem of complex line integrals on the closed
smooth pieces of a heat contour. In particular the line integral is finite. -/
theorem HeatContour.integrate_primitive {f F : ℂ → ℂ} (hf : Continuous f)
    (hF : ∀ z, HasDerivAt F (f z) z) (γ : HeatContour) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun y => f (γ.path y)*deriv γ.path y) volume a b ∧
      (∫ y in a..b, f (γ.path y)*deriv γ.path y) = F (γ.path b)-F (γ.path a) := by
  let P (l u : ℝ) := IntervalIntegrable (fun y => f (γ.path y)*deriv γ.path y) volume l u ∧
      (∫ y in l..u, f (γ.path y)*deriv γ.path y) = F (γ.path u)-F (γ.path l)
  obtain ⟨S,hS⟩ := γ.smooth_pieces
  refine concatenate_closed_pieces P (fun l v u _ _ hv hu => ?_) S a b hab (fun l u _ _ hlu hd => ?_)
  · refine ⟨hv.1.trans hu.1,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hv.1 hu.1,hv.2,hu.2]
    abel
  · rcases hlu.eq_or_lt with rfl|hlt
    · simp [P]
    have hs := hS l u hd
    have h₁ := hs.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) (by simp)
    have h₂ : IntervalIntegrable (fun y => f (γ.path y)*derivWithin γ.path (Icc l u) y) volume l u := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hlt.le]
      exact (hf.comp γ.continuous_path).continuousOn.mul h₁
    have hi : IntervalIntegrable (fun y => f (γ.path y)*deriv γ.path y) volume l u := by
      apply h₂.congr_uIoo
      intro y hy
      rw [uIoo_of_le hlt.le] at hy
      dsimp only
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    refine ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
      (((continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt).comp γ.continuous_path).continuousOn) (fun y hy => ?_) hi⟩
    apply (hF _).comp
    exact ((hs.differentiableOn (by simp) _ ⟨hy.1.le,hy.2.le⟩).differentiableAt (Icc_mem_nhds hy.1 hy.2)).hasDerivAt

/-- Any two finite pieces of heat contours with the same endpoints have equal
integrals for every entire integrand, including the polynomial heat kernel. -/
theorem contour_integral_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (γ η : HeatContour)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (h₀ : γ.path a = η.path c) (h₁ : γ.path b = η.path d) :
    (∫ y in a..b, f (γ.path y)*deriv γ.path y) = ∫ y in c..d, f (η.path y)*deriv η.path y := by
  obtain ⟨F,hF⟩ := hf.isExactOn_univ
  have hF' (z : ℂ) := hF z (mem_univ _)
  rw [(γ.integrate_primitive hf.continuous hF' hab).2,(η.integrate_primitive hf.continuous hF' hcd).2,h₀,h₁]

end ZeroEvolution
