/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ReturnTime
import Mathlib.Analysis.Complex.Norm

noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace ZeroEvolution

/-- The real-axis height from the two explicit branches of the semicircle
potential, on the positive half-axis. -/
def realModeHeight (d x : ℝ) :=
  if x^2 ≤ 4*d then (Real.log d - 1)/2 + x^2/(4*d)
  else let p := (x+Real.sqrt (x^2-4*d))/2
       Real.log p + d/(2*p^2)

private theorem return_negative_on_initial_band {d : ℝ} (hd : 1/4 ≤ d) (hd' : d ≤ 1) :
    returnEquation d < 0 := by
  have d0 : 0 < d := by linarith
  have hl := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) d0)
  rw [Real.log_mul (by norm_num) d0.ne'] at hl
  have hl2 : 1/2 < Real.log 2 := by
    have he := Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
    norm_num at he ⊢
    linarith
  have hb : 2*d-2+1/(2*d) ≤ 1/2 := by
    have hmul := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 4*d-1) (sub_nonpos.mpr hd')
    apply (le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ)<2) d0))
    field_simp
    nlinarith
  unfold returnEquation
  linarith

private theorem exterior_tip_negative {d : ℝ} (hd : 0 < d) (he : 4*d < 1) :
    realModeHeight d 1 < 0 := by
  let p := (1+Real.sqrt (1-4*d))/2
  have hp : 1/2 ≤ p := by dsimp [p]; linarith [Real.sqrt_nonneg (1-4*d)]
  have hp₀ : 0 < p := by linarith
  have hp₁ : p < 1 := by
    dsimp [p]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1-4*d), Real.sqrt_nonneg (1-4*d)]
  have eq : d = p*(1-p) := by dsimp [p]; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1-4*d)]
  have hb : d/(2*p^2) ≤ 1-p := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (mul_nonneg hp₀.le (sub_nonneg.mpr hp₁.le)) (by linarith : 0 ≤ 2*p-1)]
  have hl := Real.log_lt_sub_one_of_pos hp₀ hp₁.ne
  simpa [realModeHeight, not_le.mpr he, p] using (show Real.log p + d/(2*p^2) < 0 by linarith)

theorem realModeHeight_tip_nonneg_iff {d y : ℝ} (hd : 0 < d) (hy : 1 < y)
    (he : returnEquation y = 0) : 0 ≤ realModeHeight d 1 ↔ y ≤ d := by
  by_cases hb : 1 ≤ 4*d
  · have ht : realModeHeight d 1 = returnEquation d/2 := by
      simp [realModeHeight, returnEquation, hb]
      ring
    rw [ht]
    by_cases h₁ : d ≤ 1
    · have h := return_negative_on_initial_band (by linarith : 1/4 ≤ d) h₁
      constructor <;> intro ha <;> linarith
    · have hp : d ∈ Ici 1 := (le_of_not_ge h₁)
      have iff := returnEquation_strictMono.le_iff_le hy.le hp
      rw [he] at iff
      constructor <;> intro h
      · exact iff.mp (by linarith)
      · linarith [iff.mpr h]
  · have h := exterior_tip_negative hd (lt_of_not_ge hb)
    constructor <;> intro ha <;> linarith

/-- The small mode has positive height at the exterior crossing p = 1. -/
theorem realModeHeight_crossing {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    realModeHeight d (1+d) = d/2 := by
  have h : 4*d < (1+d)^2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hd'.ne)]
  have he : (1+d)^2-4*d = (1-d)^2 := by ring
  simp [realModeHeight, not_le.mpr h, he, Real.sqrt_sq (sub_nonneg.mpr hd'.le),
    show 1+d+(1-d) = 2 by ring]

/-- The full band height dominates the interior crossing on the real segment
from the circle tip to 2 in the supercritical range. -/
theorem crossing_below_full_height {h x y : ℝ} (hy : 1 < y) (he : returnEquation y = 0)
    (hh : y ≤ h) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    (x-1)^2/(2*h) ≤ realModeHeight h x := by
  have h₀ : 0 < h := by linarith
  have hb : x^2 ≤ 4*h := by nlinarith [mul_nonneg (by linarith : 0 ≤ 2-x) (by linarith : 0 ≤ 2+x)]
  have ht := (realModeHeight_tip_nonneg_iff h₀ hy he).mpr hh
  have h₁ : (1:ℝ) ≤ 4*h := by linarith
  simp [realModeHeight, hb, h₁] at ht ⊢
  field_simp at ht ⊢
  nlinarith [mul_nonneg (by linarith : 0 ≤ x-1) (by linarith : 0 ≤ 3-x)]

/-- The band and exterior expressions agree at the edge of the band. -/
theorem realModeHeight_continuous_from_tip {d : ℝ} (hd : 0 < d) :
    Continuous (fun x : ℝ => realModeHeight d (max 1 x)) := by
  let u := fun x : ℝ => max 1 x
  let p := fun x : ℝ => (u x + Real.sqrt ((u x)^2-4*d))/2
  have hp x : 0 < p x := by
    dsimp [p,u]
    linarith [le_max_left 1 x, Real.sqrt_nonneg ((max 1 x)^2-4*d)]
  have hcp : Continuous p := by dsimp [p,u]; fun_prop
  apply Continuous.if_le (f := fun x => (u x)^2) (g := fun _ => 4*d)
    (f' := fun x => (Real.log d-1)/2+(u x)^2/(4*d))
    (g' := fun x => Real.log (p x)+d/(2*(p x)^2))
  · dsimp [u]; fun_prop
  · exact (hcp.log (fun x => (hp x).ne')).add
      (continuous_const.div ((continuous_const.mul (hcp.pow 2))) (fun x => by positivity))
  · dsimp [u]; fun_prop
  · exact continuous_const
  · intro x hx
    have pe : p x = u x/2 := by simp [p, hx]
    have ps : (p x)^2 = d := by rw [pe]; nlinarith
    have pl : 2*Real.log (p x) = Real.log d := by rw [← ps, Real.log_pow]; norm_num
    rw [ps, hx]
    field_simp
    nlinarith

/-- Below the return an interior mode exceeds both endpoint heights
on the positive real axis. -/
theorem subcritical_crossing {h y : ℝ} (hh : 0 < h) (hy : 1 < y)
    (he : returnEquation y = 0) (ht : h < y) :
    ∃ s : ℝ, 0 < s ∧ s < 1/4 ∧ h*s < 1 ∧
      max 0 (realModeHeight h (1+h*s)) < s*realModeHeight (h*s) (1+h*s) := by
  have htip : realModeHeight h 1 < 0 := lt_of_not_ge (fun hs => ht.not_ge
    ((realModeHeight_tip_nonneg_iff hh hy he).mp hs))
  let s (n : ℕ) := 1/((n:ℝ)+1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs' : Tendsto (fun n => h*s n) atTop (𝓝 0) := by simpa using hs.const_mul h
  have hu : Tendsto (fun n => 1+h*s n) atTop (𝓝 1) := by simpa using hs'.const_add 1
  have hc := (realModeHeight_continuous_from_tip hh).continuousAt.tendsto.comp hu
  have hl : Tendsto (fun n => realModeHeight h (1+h*s n)) atTop (𝓝 (realModeHeight h 1)) := by
    have hm (n : ℕ) : 1 ≤ 1+h*s n := by
      have hpos : 0 ≤ h*s n := by dsimp [s]; positivity
      linarith
    simpa [Function.comp_def, max_eq_right (hm _)] using hc
  obtain ⟨n, hn, hn', hn''⟩ := ((hs.eventually_lt_const (by norm_num : (0:ℝ)<1/4)).and
    ((hs'.eventually_lt_const zero_lt_one).and (hl.eventually_lt_const htip))).exists
  have hn₀ : 0 < s n := by dsimp [s]; positivity
  refine ⟨s n, hn₀, hn, hn', ?_⟩
  rw [max_eq_left hn''.le, realModeHeight_crossing (mul_pos hh hn₀) hn']
  positivity

/-- At a stationary unit label inside the unit target disk the mode height
is nonpositive. -/
theorem stationary_disk_height {p : ℂ} (hp : ‖p‖ = 1) {d : ℝ} (hd : 0 < d)
    (hw : ‖p+(d:ℂ)/p‖ ≤ 1) :
    Real.log ‖p‖ + d/2*(p⁻¹^2).re ≤ 0 := by
  have hp' : p.normSq = 1 := by rw [← Complex.sq_norm, hp]; norm_num
  have hs : p.re^2+p.im^2 = 1 := by simpa [Complex.normSq_apply,sq] using hp'
  have h := sq_le_sq' (by linarith [norm_nonneg (p+(d:ℂ)/p)] : -1 ≤ ‖p+(d:ℂ)/p‖) hw
  rw [Complex.sq_norm] at h
  simp [hp, div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
    hp', Complex.normSq_apply, sq] at h ⊢
  nlinarith [congrArg ((d^2)*·) hs, sq_pos_of_pos hd]

/-- Pairing opposite poles on the real axis gives the unit-boundary comparison
before taking logarithms and integrating. -/
theorem circle_paired_factors {w : ℂ} (hw : ‖w‖ = 1) (x : ℝ) :
    |1-x^2| ≤ ‖(w-x)*(w+x)‖ := by
  rw [show (w-(x:ℂ))*(w+x)=w^2-(x:ℂ)^2 by ring]
  calc
    |1-x^2| = |‖w^(2:ℕ)‖ - ‖(x:ℂ)^(2:ℕ)‖| := by
      rw [Complex.norm_pow, Complex.norm_pow, hw, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ _ := abs_norm_sub_norm_le _ _

end ZeroEvolution
