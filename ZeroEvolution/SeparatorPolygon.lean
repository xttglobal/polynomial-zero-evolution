/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SeparatorWinding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Field.Periodic

noncomputable section
open Filter Set Real Complex
open scoped Topology
namespace ZeroEvolution

/-- The flat transition traverses each edge injectively up to its endpoints. -/
theorem smoothTransition_strictMonoOn : StrictMonoOn Real.smoothTransition (Icc 0 1) := by
  intro x hx y hy h
  by_cases h0 : x=0
  · subst x; simpa using Real.smoothTransition.pos_of_pos h
  by_cases h1 : y=1
  · subst y; simpa using Real.smoothTransition.lt_one_of_lt_one h
  have hx' : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
  have hy' : 0 < 1-y := sub_pos.mpr (lt_of_le_of_ne hy.2 h1)
  have hneg : expNegInvGlue x < expNegInvGlue y := by
    simp only [expNegInvGlue,if_neg hx'.not_ge,if_neg (hx'.trans h).not_ge,Real.exp_lt_exp,neg_lt_neg_iff]
    exact (inv_lt_inv₀ (hx'.trans h) hx').2 h
  unfold Real.smoothTransition
  rw [div_lt_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  have hmul := mul_lt_mul_of_pos_right hneg (expNegInvGlue.pos_of_pos hy')
  have hmul' := mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith : 1-y ≤ 1-x))
    (expNegInvGlue.nonneg y)
  nlinarith

/-- Smooth parametrization of a polygonal chain, with zero velocity to
all orders at the vertices. The integer index permits exact periodicity. -/
def polygonPath (v : ℤ → ℂ) (s : ℝ) : ℂ :=
  v ⌊s⌋ + (Real.smoothTransition (s-⌊s⌋):ℂ)*(v (⌊s⌋+1)-v ⌊s⌋)

theorem polygonPath_on (v : ℤ → ℂ) (k : ℤ) {s : ℝ} (hs : s ∈ Icc (k:ℝ) (k+1)) :
    polygonPath v s = v k + (Real.smoothTransition (s-k):ℂ)*(v (k+1)-v k) := by
  rcases lt_or_eq_of_le hs.2 with h|h
  · simp [polygonPath,Int.floor_eq_iff.mpr ⟨hs.1,h⟩]
  · rw [h]
    simp [polygonPath,Int.floor_add_one]

theorem polygonPath_smooth (v : ℤ → ℂ) : ContDiff ℝ (⊤ : ℕ∞) (polygonPath v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let k := ⌊x⌋
  have hk : (k:ℝ) ≤ x := Int.floor_le x
  have hk' : x < (k:ℝ)+1 := Int.lt_floor_add_one x
  let f (s : ℝ) := v k+(Real.smoothTransition (s-k):ℂ)*(v (k+1)-v k)-
    (1-(Real.smoothTransition (s-(k-1:ℤ)):ℂ))*(v k-v (k-1))
  have hreal : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hstep (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (Real.smoothTransition (s-a):ℂ)) :=
    hreal.comp (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hc : ContDiff ℝ (⊤ : ℕ∞) f := (contDiff_const.add ((hstep k).mul contDiff_const)).sub
    ((contDiff_const.sub (hstep (k-1:ℤ))).mul contDiff_const)
  apply hc.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by linarith : (k:ℝ)-1 < x) hk'] with s hs
  by_cases h : (k:ℝ) ≤ s
  · rw [polygonPath_on v k ⟨h,hs.2.le⟩]
    dsimp only [f]
    rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith : 1 ≤ s-(k-1:ℤ))]
    simp
  · have hs' : s ∈ Icc ((k-1:ℤ):ℝ) ((k-1:ℤ)+1:ℝ) := by push_cast; constructor <;> linarith [hs.1]
    rw [polygonPath_on v (k-1) hs']
    simp only [f,sub_add_cancel,Real.smoothTransition.zero_of_nonpos (by linarith : s-k ≤ 0),ofReal_zero,zero_mul,add_zero]
    ring

theorem polygonPath_periodic {v : ℤ → ℂ} {m : ℤ} (h : Function.Periodic v m) :
    Function.Periodic (polygonPath v) (m:ℝ) := by
  intro s
  unfold polygonPath
  rw [Int.floor_add_intCast,h,show ⌊s⌋+m+1=⌊s⌋+1+m by omega,h,Int.cast_add]
  ring_nf

/-- Half-open edges of a simple polygon identify their integer index and
edge parameter. The resulting smoothly parametrized path is injective
throughout one half-open period. -/
theorem polygonPath_simple (v : ℤ → ℂ) {m : ℕ} (hm : 0 < m)
    (h : ∀ i ∈ Ico (0:ℤ) m, ∀ j ∈ Ico (0:ℤ) m, ∀ a ∈ Ico (0:ℝ) 1, ∀ b ∈ Ico (0:ℝ) 1,
      v i+(a:ℂ)*(v (i+1)-v i) = v j+(b:ℂ)*(v (j+1)-v j) → i=j ∧ a=b) :
    InjOn (fun t : ℝ => polygonPath v (m*t)) (Ico 0 1) := by
  intro s hs t ht e
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hb (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : ⌊(m:ℝ)*x⌋ ∈ Ico (0:ℤ) m := by
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg hm'.le hx.1),Int.floor_lt.mpr ?_⟩
    push_cast
    nlinarith [mul_lt_mul_of_pos_left hx.2 hm']
  have hh (x : ℝ) : x-⌊x⌋ ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x),by linarith [Int.lt_floor_add_one x]⟩
  have hh' (x : ℝ) : Real.smoothTransition (x-⌊x⌋) ∈ Ico (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.lt_one_of_lt_one (hh x).2⟩
  obtain ⟨hi,ha⟩ := h _ (hb s hs) _ (hb t ht) _ (hh' _) _ (hh' _) e
  have eq := smoothTransition_strictMonoOn.injOn (Ico_subset_Icc_self (hh ((m:ℝ)*s)))
    (Ico_subset_Icc_self (hh ((m:ℝ)*t))) ha
  rw [hi] at eq
  exact mul_left_cancel₀ hm'.ne' (sub_left_inj.mp eq)

end ZeroEvolution
