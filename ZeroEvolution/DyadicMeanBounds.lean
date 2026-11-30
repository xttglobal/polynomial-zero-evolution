/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPolar

noncomputable section
open Filter MeasureTheory Real Metric
open scoped Topology
namespace ZeroEvolution

theorem dyadicRadius_succ (j : ℕ) : dyadicRadius (j+1) = dyadicRadius j/2 := by
  simp [dyadicRadius,pow_succ,div_eq_mul_inv]

/-- At a point of positive finite area density, vanishing limiting mean and
the two dyadic Jensen inequalities give two-sided quadratic growth. -/
theorem dyadic_means_of_positive_density (J m : ℕ → ℝ) {D : ℝ} (hD : 0 < D)
    (hd : Tendsto (fun j => m j/(dyadicRadius j)^2) atTop (𝓝 D))
    (hz : Tendsto J atTop (𝓝 0))
    (hlayer : ∀ᶠ j in atTop, log 2*m (j+1) ≤ J j-J (j+1) ∧ J j-J (j+1) ≤ log 2*m j) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j in atTop,
      c*(dyadicRadius j)^2 ≤ J j ∧ J j ≤ C*(dyadicRadius j)^2 := by
  let L := log 2
  have hL : 0 < L := log_pos (by norm_num)
  let C := 4*L*D
  let c := L*D/8
  refine ⟨c,C,by dsimp [c]; positivity,by dsimp [C]; positivity,?_⟩
  have he : ∀ᶠ j in atTop, D/2*(dyadicRadius j)^2 ≤ m j ∧ m j ≤ (2*D)*(dyadicRadius j)^2 := by
    filter_upwards [hd.eventually_const_lt (half_lt_self hD),hd.eventually_lt_const (by linarith : D < 2*D)] with j hj hk
    exact ⟨((lt_div_iff₀ (sq_pos_of_pos (dyadicRadius_pos j))).mp hj).le,
      ((div_lt_iff₀ (sq_pos_of_pos (dyadicRadius_pos j))).mp hk).le⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and hlayer)
  have hJ j (hj : N ≤ j) : J (j+1) ≤ J j := by
    have := (hN _ (by omega : N ≤ j+1)).1.1
    have := (hN j hj).2.1
    have hm : 0 ≤ m (j+1) := (mul_nonneg (by positivity) (sq_nonneg _)).trans
      (hN _ (by omega : N ≤ j+1)).1.1
    linarith [mul_nonneg hL.le hm]
  have hpos j (hj : N ≤ j) : 0 ≤ J j := by
    apply le_of_tendsto hz
    filter_upwards [eventually_ge_atTop j] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hJ k (hj.trans hk)).trans ih
  let U (j : ℕ) := J j-C*(dyadicRadius j)^2
  have hU j (hj : N ≤ j) : U j ≤ U (j+1) := by
    have hm := mul_le_mul_of_nonneg_left (hN j hj).1.2 hL.le
    have hh := (hN j hj).2.2
    dsimp [U,C]
    rw [dyadicRadius_succ]
    change J j-J (j+1) ≤ L*m j at hh
    nlinarith [mul_nonneg (mul_nonneg hL.le hD.le) (sq_nonneg (dyadicRadius j))]
  have ht := (tendsto_nhdsWithin_iff.mp dyadicRadius_tendsto).1
  have hu : Tendsto U atTop (𝓝 0) := by simpa [U] using hz.sub ((ht.pow 2).const_mul C)
  filter_upwards [eventually_ge_atTop N] with j hj
  constructor
  · have hstep := (hN j hj).2.1
    change L*m (j+1) ≤ _ at hstep
    have hm := mul_le_mul_of_nonneg_left (hN _ (by omega : N ≤ j+1)).1.1 hL.le
    rw [dyadicRadius_succ] at hm
    dsimp [c]
    nlinarith [hpos (j+1) (by omega)]
  · have hle : U j ≤ 0 := by
      apply ge_of_tendsto hu
      filter_upwards [eventually_ge_atTop j] with k hk
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact ih.trans (hU k (hj.trans hk))
    exact sub_nonpos.mp hle

end ZeroEvolution
