/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleModeComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Real Set Filter
namespace ZeroEvolution

private def bandEnergy (x d : ℝ) := d*(Real.log d-1)/2+x^2/4
private def labelEnergy (x p : ℝ) := p*(x-p)*Real.log p + (x-p)^2/2
private def realLabel (x d : ℝ) := (x+Real.sqrt (x^2-4*d))/2

private theorem bandEnergy_deriv (x : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (bandEnergy x) (Real.log d/2) d := by
  have h := (((hasDerivAt_id d).mul ((Real.hasDerivAt_log hd.ne').sub_const 1)).div_const 2).add_const (x^2/4)
  apply h.congr_deriv
  simp [hd.ne']

private theorem labelEnergy_deriv (x : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (labelEnergy x) ((x-2*p)*Real.log p) p := by
  have hi := (hasDerivAt_id p).const_sub x
  have H := (((hasDerivAt_id p).mul hi).mul (Real.hasDerivAt_log hp.ne')).add ((hi.pow 2).div_const 2)
  apply H.congr_deriv
  simp [hp.ne']
  field_simp
  ring

private theorem inc_of_deriv {f v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t) (hv : ∀ t ∈ Icc a b, 0 ≤ v t) : f a ≤ f b := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t (interior_subset ht)).deriv ▸ hv t (interior_subset ht))
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private theorem dec_of_deriv {f v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t) (hv : ∀ t ∈ Icc a b, v t ≤ 0) : f b ≤ f a :=
  neg_le_neg_iff.mp (inc_of_deriv (f := fun t => -f t) hab (fun t ht => (hd t ht).neg) (fun t ht => neg_nonneg.mpr (hv t ht)))

private theorem band_increasing {x a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : bandEnergy x a ≤ bandEnergy x b :=
  inc_of_deriv hab (fun _ ht => bandEnergy_deriv _ (by linarith [ht.1]))
    (fun _ ht => div_nonneg (Real.log_nonneg (ha.trans ht.1)) (by norm_num))

private theorem band_decreasing {x a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) : bandEnergy x b ≤ bandEnergy x a :=
  dec_of_deriv hab (fun _ ht => bandEnergy_deriv _ (ha.trans_le ht.1))
    (fun _ ht => div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (ha.le.trans ht.1) (ht.2.trans hb)) (by norm_num))

private theorem label_decreasing {x a b : ℝ} (hx : x/2 ≤ a) (ha : 1 ≤ a) (hab : a ≤ b) :
    labelEnergy x b ≤ labelEnergy x a :=
  dec_of_deriv hab (fun _ ht => labelEnergy_deriv _ (by linarith [ht.1]))
    (fun t ht => mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) (Real.log_nonneg (ha.trans ht.1)))

private theorem label_at_most_crossing {x p : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) (hp : x/2 ≤ p) :
    labelEnergy x p ≤ (x-1)^2/2 := by
  have e : labelEnergy x 1 = (x-1)^2/2 := by simp [labelEnergy]
  rw [← e]
  rcases le_total 1 p with h|h
  · exact label_decreasing (by linarith) le_rfl h
  · exact inc_of_deriv h (fun _ ht => labelEnergy_deriv _ (by linarith [ht.1]))
      (fun _ ht => mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.1]) (Real.log_nonpos (by linarith [ht.1]) ht.2))

private theorem band_energy_eq {x d : ℝ} (hd : 0 < d) (hb : x^2 ≤ 4*d) :
    d*realModeHeight d x = bandEnergy x d := by
  rw [realModeHeight,if_pos hb,bandEnergy]
  field_simp

private theorem exterior_energy_eq {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (hb : 4*d ≤ x^2) :
    d*realModeHeight d x = labelEnergy x (realLabel x d) := by
  let p := realLabel x d
  have hp : 0 < p := by dsimp [p,realLabel]; linarith [Real.sqrt_nonneg (x^2-4*d)]
  have he : d = p*(x-p) := by dsimp [p,realLabel]; nlinarith [Real.sq_sqrt (sub_nonneg.mpr hb)]
  rcases eq_or_lt_of_le hb with e|e
  · have hp' : p = x/2 := by simp [p,realLabel,e]
    have hd' : d = (x/2)^2 := by nlinarith
    rw [band_energy_eq hd e.ge]
    change bandEnergy x d = labelEnergy x p
    rw [hp',hd',bandEnergy,labelEnergy,Real.log_pow]
    ring
  · rw [realModeHeight,if_neg (not_le.mpr e)]
    change d*(Real.log p+d/(2*p^2)) = labelEnergy x p
    rw [he,labelEnergy]
    field_simp

private theorem edge_energies {x : ℝ} (hx : 0 < x) :
    bandEnergy x (x^2/4) = labelEnergy x (x/2) := by
  have he : x^2/4 = (x/2)^2 := by ring
  rw [bandEnergy,labelEnergy,he,Real.log_pow]
  ring

/-- A positive scalar degree fraction cannot exceed the full-time height on
the positive real axis beyond the unit circle in the supercritical regime. -/
theorem realModeHeight_full_ge {h x y s : ℝ} (hy : 1 < y) (he : returnEquation y = 0)
    (hh : y ≤ h) (hx : 1 ≤ x) (hs : 0 < s) (hs' : s ≤ 1) :
    s*realModeHeight (h*s) x ≤ realModeHeight h x := by
  let d := h*s
  let E := x^2/4
  have h₀ : 0 < h := by linarith
  have hx₀ : 0 < x := by linarith
  have hd : 0 < d := mul_pos h₀ hs
  have he₀ : 0 < E := by dsimp [E]; positivity
  have hd' : d ≤ h := by dsimp [d]; nlinarith [mul_nonneg h₀.le (sub_nonneg.mpr hs')]
  suffices d*realModeHeight d x ≤ h*realModeHeight h x by
    exact (mul_le_mul_iff_right₀ h₀).mp (by simpa [d,mul_assoc] using this)
  have hlabel (a : ℝ) : x/2 ≤ realLabel x a := by dsimp [realLabel]; linarith [Real.sqrt_nonneg (x^2-4*a)]
  by_cases hx2 : x ≤ 2
  · have hE : E ≤ 1 := by dsimp [E]; nlinarith [mul_nonneg (by linarith : 0 ≤ 2-x) (by linarith : 0 ≤ 2+x)]
    have hcross := (mul_le_mul_of_nonneg_left (crossing_below_full_height hy he hh hx hx2) h₀.le)
    have hc : (x-1)^2/2 ≤ h*realModeHeight h x := by
      calc (x-1)^2/2 = h*((x-1)^2/(2*h)) := by field_simp
           _ ≤ _ := hcross
    rcases le_total d E with h|h
    · exact (exterior_energy_eq hx₀ hd (by dsimp [E] at h; linarith)).le.trans
        ((label_at_most_crossing hx hx2 (hlabel d)).trans hc)
    · rw [band_energy_eq hd (by dsimp [E] at h; linarith)]
      rcases le_total d 1 with h₁|h₁
      · exact (band_decreasing he₀ h h₁).trans ((edge_energies hx₀).le.trans
          ((label_at_most_crossing hx hx2 le_rfl).trans hc))
      · rw [band_energy_eq h₀ (by dsimp [E] at hE; linarith)]
        exact band_increasing h₁ hd'
  · have hE : 1 ≤ E := by dsimp [E]; nlinarith [mul_nonneg (by linarith : 0 ≤ x-2) (by linarith : 0 ≤ x+2)]
    rcases le_total h E with hb|hb
    · rw [exterior_energy_eq hx₀ hd (by dsimp [E] at hb; linarith),
          exterior_energy_eq hx₀ h₀ (by dsimp [E] at hb; linarith)]
      apply label_decreasing (hlabel h) (by linarith [hlabel h])
      unfold realLabel
      gcongr <;> linarith
    · rw [band_energy_eq h₀ (by dsimp [E] at hb; linarith)]
      rcases le_total d E with h|h
      · rw [exterior_energy_eq hx₀ hd (by dsimp [E] at h; linarith)]
        exact (label_decreasing le_rfl (by linarith) (hlabel d)).trans
          ((edge_energies hx₀).symm.le.trans (band_increasing hE hb))
      · rw [band_energy_eq hd (by dsimp [E] at h; linarith)]
        exact band_increasing (hE.trans h) hd'


theorem realModeHeight_nonneg_supercritical {h x y : ℝ} (hy : 1 < y) (he : returnEquation y = 0)
    (hh : y ≤ h) (hx : 1 ≤ x) : 0 ≤ realModeHeight h x := by
  have h₀ : 0 < h := by linarith
  by_cases hb : x^2 ≤ 4*h
  · have H := (realModeHeight_tip_nonneg_iff h₀ hy he).mpr hh
    have ht : (1:ℝ)^2 ≤ 4*h := by nlinarith
    simp only [realModeHeight,if_pos ht] at H
    rw [realModeHeight,if_pos hb]
    have hx' : (1:ℝ)^2 ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
    linarith [div_le_div_of_nonneg_right hx' (by positivity : 0 ≤ 4*h)]
  · have hx' : 2 < x := by
      by_contra! e
      nlinarith [mul_nonneg (sub_nonneg.mpr e) (by linarith : 0 ≤ 2+x)]
    rw [realModeHeight,if_neg hb]
    exact add_nonneg (Real.log_nonneg (by linarith [Real.sqrt_nonneg (x^2-4*h)])) (by positivity)


/-- The real Gaussian penalty has no contact with the semicircle branch
above the value at its center. -/
theorem realModeHeight_gaussian {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    realModeHeight h x - x^2/(2*h) ≤ (Real.log h-1)/2 := by
  by_cases hb : x^2 ≤ 4*h
  · rw [realModeHeight,if_pos hb]
    have heq : x^2/(2*h) = 2*(x^2/(4*h)) := by field_simp; ring
    rw [heq]
    linarith [div_nonneg (sq_nonneg x) (by positivity : 0 ≤ 4*h)]
  · let p := realLabel x h
    have ht := lt_of_not_ge hb
    have hp : 0 < p := by dsimp [p,realLabel]; linarith [Real.sqrt_pos.mpr (sub_pos.mpr ht)]
    have eq : h = p*(x-p) := by dsimp [p,realLabel]; nlinarith [Real.sq_sqrt (sub_nonneg.mpr ht.le)]
    have he : x = p+h/p := by rw [eq]; field_simp; ring
    have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hp) hh)
    rw [Real.log_div (pow_ne_zero _ hp.ne') hh.ne',Real.log_pow] at hlog
    rw [realModeHeight,if_neg hb]
    change Real.log p + h/(2*p^2) - x^2/(2*h) ≤ _
    rw [he,show Real.log p + h/(2*p^2) - (p+h/p)^2/(2*h) = Real.log p-1-(p^2/h)/2 by field_simp;ring]
    linarith

theorem realModeHeight_plateau_segment {h x t : ℝ} (hh : 1 < h) (hx : 0 ≤ x)
    (hne : realModeHeight h x < 0) (ht : t ∈ Icc 0 x) : realModeHeight h t ≤ realModeHeight h x := by
  have hb : x^2 ≤ 4*h := by
    by_contra! hext
    have hx' : 2 < x := by
      by_contra! h'
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (by linarith : 0 ≤ x+2)]
    rw [realModeHeight,if_neg (not_le.mpr hext)] at hne
    exact hne.not_ge (add_nonneg (Real.log_nonneg (by linarith [Real.sqrt_nonneg (x^2-4*h)])) (by positivity))
  have ht' : t^2 ≤ x^2 := sq_le_sq' (by linarith [ht.1]) ht.2
  simp only [realModeHeight,if_pos hb,if_pos (ht'.trans hb)]
  exact add_le_add_right (div_le_div_of_nonneg_right ht' (by linarith)) _

end ZeroEvolution
