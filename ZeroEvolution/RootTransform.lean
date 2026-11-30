/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Measures
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace ZeroEvolution

/-- Sum of the Cauchy kernels with algebraic multiplicities. -/
def rootSum (s : Multiset ℂ) (z : ℂ) := (s.map fun b => (z-b)⁻¹).sum

private theorem product_deriv (s : Multiset ℂ) {z : ℂ} (hz : z ∉ s) :
    HasDerivAt (fun y => (s.map (y-·)).prod) ((s.map (z-·)).prod * rootSum s z) z := by
  induction s using Multiset.induction_on with
  | empty => simpa [rootSum] using hasDerivAt_const z (1:ℂ)
  | cons b s ih =>
    simp only [Multiset.mem_cons, not_or] at hz
    have hd := ((hasDerivAt_id z).sub_const b).mul (ih hz.2)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    apply hd.congr_deriv
    simp only [id_eq, one_mul, rootSum, Multiset.map_cons, Multiset.sum_cons]
    field_simp [sub_ne_zero.mpr hz.1]

/-- The logarithmic derivative of any complex polynomial off its zero set. -/
theorem eval_derivative_div (P : ℂ[X]) {z : ℂ} (hz : P.eval z ≠ 0) :
    P.derivative.eval z / P.eval z = rootSum P.roots z := by
  have hz' : z ∉ P.roots := fun h => hz (isRoot_of_mem_roots h)
  have hd := (product_deriv P.roots hz').const_mul P.leadingCoeff
  have he := (IsAlgClosed.splits P).eval_eq_prod_roots
  have hd' : HasDerivAt (fun y => P.eval y) (P.leadingCoeff*((P.roots.map (z-·)).prod * rootSum P.roots z)) z :=
    hd.congr_of_eventuallyEq (.of_forall fun y => he y)
  rw [div_eq_iff hz, (P.hasDerivAt z).unique hd', he z]
  ring

theorem rootSum_hasDerivAt (s : Multiset ℂ) {z : ℂ} (hz : z ∉ s) :
    HasDerivAt (rootSum s) ((s.map fun b => -((z-b)⁻¹)^2).sum) z := by
  induction s using Multiset.induction_on with
  | empty =>
    change HasDerivAt (fun _ : ℂ => (0:ℂ)) _ z
    simpa using hasDerivAt_const z (0:ℂ)
  | cons b s ih =>
    simp only [Multiset.mem_cons, not_or] at hz
    have hd := (((hasDerivAt_id z).sub_const b).inv (sub_ne_zero.mpr hz.1)).add (ih hz.2)
    have hd' := hd.congr_of_eventuallyEq (f₁ := rootSum (b ::ₘ s))
      (.of_forall fun x => by simp [rootSum])
    exact hd'.congr_deriv (by simp [div_eq_mul_inv, inv_pow])

/-- A bound uniform in the number and separation of the real zeros. -/
theorem rootSum_bounds (s : Multiset ℂ) (hs : ∀ b ∈ s, b.im = 0) {z : ℂ} (hz : z.im ≠ 0) :
    ‖rootSum s z‖ ≤ (s.card:ℝ)/|z.im| ∧
    ‖deriv (rootSum s) z‖ ≤ (s.card:ℝ)/|z.im|^2 ∧ z.im * (rootSum s z).im ≤ 0 := by
  have nz : z ∉ s := fun h => hz (hs z h)
  rw [(rootSum_hasDerivAt s nz).deriv]
  induction s using Multiset.induction_on with
  | empty => simp [rootSum]
  | cons b s ih =>
    have hb := hs b (Multiset.mem_cons_self ..)
    have hrest : ∀ x ∈ s, x.im = 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    obtain ⟨h₁,h₂,h₃⟩ := ih hrest (fun h => hz (hrest z h))
    have hlow : |z.im| ≤ ‖z-b‖ := by simpa [hb] using Complex.abs_im_le_norm (z-b)
    have hpos := abs_pos.mpr hz
    have hbound : ‖(z-b)⁻¹‖ ≤ 1/|z.im| := by
      rw [norm_inv, ← one_div]
      exact one_div_le_one_div_of_le hpos hlow
    have hsign : z.im * ((z-b)⁻¹).im ≤ 0 := by
      simp only [Complex.inv_im, Complex.sub_im, hb, sub_zero]
      have he : z.im * (-z.im / (z-b).normSq) = -(z.im^2 / (z-b).normSq) := by ring
      rw [he]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (normSq_nonneg _))
    simp only [rootSum, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, Complex.add_im, mul_add]
    refine ⟨(norm_add_le ..).trans (by change _ + ‖rootSum s z‖ ≤ _; linarith [show
      ((s.card:ℝ)+1)/|z.im| = s.card/|z.im| + 1/|z.im| by ring]), ?_, by
      change z.im * _ + z.im * (rootSum s z).im ≤ _; linarith⟩
    apply (norm_add_le ..).trans
    rw [norm_neg, norm_pow]
    have hb₂ := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    rw [div_pow, one_pow] at hb₂
    linarith [show ((s.card:ℝ)+1)/|z.im|^2 = s.card/|z.im|^2 + 1/|z.im|^2 by ring]

end ZeroEvolution
