/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatPowers

noncomputable section
open Polynomial Finset Complex
namespace ZeroEvolution

theorem heat_of_natDegree_le_one (N : ℕ) (τ : ℂ) (P : ℂ[X]) (h : P.natDegree ≤ 1) :
    heat N τ P = P := by
  rw [heat, sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [iterate_derivative_eq_zero (show P.natDegree < 2*j by omega), mul_zero]
  · simp

/-- Negative-time heat on a monomial, with the initial degree N in the denominator. -/
def hermiteValue (N : ℕ) (h : ℝ) (j : ℕ) (z : ℂ) := (heat N (-h) (X^j)).eval z

@[simp] theorem hermiteValue_zero (N : ℕ) (h : ℝ) (z : ℂ) : hermiteValue N h 0 z = 1 := by
  simp [hermiteValue, heat_of_natDegree_le_one]

@[simp] theorem hermiteValue_one (N : ℕ) (h : ℝ) (z : ℂ) : hermiteValue N h 1 z = z := by
  simp [hermiteValue, heat_of_natDegree_le_one]

private theorem value_recurrence {N j : ℕ} (hj : j+1 < N) (h : ℝ) (z : ℂ) :
    hermiteValue N h (j+2) z = z*hermiteValue N h (j+1) z -
      (↑(h*(j+1)/(N:ℝ)) : ℂ) * hermiteValue N h j z := by
  simp [hermiteValue, heat_power_recurrence hj, Complex.ofReal_div, Complex.ofReal_mul]

private theorem ratio_invariant {N k : ℕ} (h : ℝ) (z : ℂ) (hk : k ≤ N)
    (good : ℂ → Prop) (hz : good z) (hn : ∀ r, good r → r ≠ 0)
    (hs : ∀ i < k, ∀ r, good r → good (z - (↑(h*i/(N:ℝ)) : ℂ)/r)) :
    hermiteValue N h k z ≠ 0 := by
  cases k with
  | zero => simp
  | succ k =>
    suffices ∀ j ≤ k, hermiteValue N h j z ≠ 0 ∧
        good (hermiteValue N h (j+1) z / hermiteValue N h j z) by
      obtain ⟨_, hg⟩ := this k le_rfl
      exact fun e => hn _ hg (by rw [e, zero_div])
    intro j
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      intro hj
      obtain ⟨h₀, hr⟩ := ih (by omega)
      have h₁ : hermiteValue N h (j+1) z ≠ 0 := fun e => hn _ hr (by rw [e, zero_div])
      refine ⟨h₁, ?_⟩
      have eqr : hermiteValue N h (j+2) z / hermiteValue N h (j+1) z =
          z - (↑(h*(j+1)/(N:ℝ)) : ℂ)/(hermiteValue N h (j+1) z / hermiteValue N h j z) := by
        rw [value_recurrence (by omega)]
        field_simp
      rw [eqr]
      simpa using hs (j+1) (by omega) _ hr

/-- All heat zeros of a single power at negative real time lie on the real line. -/
theorem hermiteValue_ne_zero_of_im {N k : ℕ} (hk : k ≤ N) {h : ℝ} (hh : 0 ≤ h)
    {z : ℂ} (hz : z.im ≠ 0) : hermiteValue N h k z ≠ 0 := by
  apply ratio_invariant h z hk (fun r => 0 < z.im * r.im) (mul_self_pos.mpr hz)
  · rintro r hr rfl
    simp at hr
  · intro i hi r hr
    let c : ℝ := h*i/N
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have he : (z - (c:ℂ)/r).im = z.im + c*r.im/r.normSq := by
      simp [Complex.div_im]
    change 0 < z.im * (z - (c:ℂ)/r).im
    rw [he, mul_add]
    have heq : z.im * (c*r.im/r.normSq) = c * (z.im*r.im)/r.normSq := by ring
    rw [heq]
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hz)
      (div_nonneg (mul_nonneg hc hr.le) (Complex.normSq_nonneg _))

/-- The norm of every zero is at most twice the square root of the mode variance. -/
theorem hermiteValue_ne_zero_of_norm {N k : ℕ} (hk : k ≤ N) {h : ℝ} (hh : 0 ≤ h)
    {z : ℂ} (hz : 2*Real.sqrt (h*k/N) < ‖z‖) : hermiteValue N h k z ≠ 0 := by
  have hz₀ : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hz
  apply ratio_invariant h z hk (fun r => ‖z‖/2 < ‖r‖) (by linarith)
  · rintro r hr rfl
    simp at hr
    linarith
  · intro i hi r hr
    let c : ℝ := h*i/N
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hc' : c ≤ h*k/N := by dsimp [c]; gcongr
    have hm : 4*(h*k/N) < ‖z‖^2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ h*k/N by positivity),
        sq_lt_sq' (by nlinarith [Real.sqrt_nonneg (h*k/N)] : -‖z‖ < 2*Real.sqrt (h*k/N)) hz]
    have hr₀ : 0 < ‖r‖ := by linarith
    have hb : c/‖r‖ < ‖z‖/2 := by
      apply (div_lt_iff₀ hr₀).mpr
      nlinarith [mul_lt_mul_of_pos_left hr hz₀]
    have hh' := norm_sub_norm_le z ((c:ℂ)/r)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at hh'
    change ‖z‖/2 < ‖z - (c:ℂ)/r‖
    linarith

theorem hermite_root_support {N k : ℕ} (hk : k ≤ N) {h : ℝ} (hh : 0 ≤ h)
    {z : ℂ} (hz : (heat N (-h) (X^k)).IsRoot z) :
    z.im = 0 ∧ ‖z‖ ≤ 2*Real.sqrt (h*k/N) :=
  ⟨by_contra fun hi => hermiteValue_ne_zero_of_im hk hh hi hz,
   le_of_not_gt fun hn => hermiteValue_ne_zero_of_norm hk hh hn hz⟩

end ZeroEvolution
