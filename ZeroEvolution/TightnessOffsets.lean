/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Tightness

noncomputable section
open MeasureTheory Filter Set Real Metric Polynomial
open scoped Topology NNReal
namespace ZeroEvolution

/-- Constant relating the root potential of Q to its log with the input P's normalization. -/
def logOffset (N : ℕ) (P Q : ℂ[X]) :=
  (log (radialMahler Q 1) - log (radialMahler P 1)) / N

theorem log_growth_le {N : ℕ} (hn : 0 < N) {Q : ℂ[X]} (hq : Q ≠ 0)
    (hd : Q.natDegree ≤ N) {r : ℝ} (hr : 1 ≤ r) :
    log (radialMahler Q r) - log (radialMahler Q 1) ≤ N * log r := by
  have h := radialMean_le_mass (zeroMeasure N Q) hr
  rw [radialMean_zeroMeasure _ hq hr, zeroMeasure_mass, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_natCast, div_le_iff₀ (by exact_mod_cast hn : 0 < (N : ℝ)), mul_right_comm,
    div_mul_cancel₀ _ (by exact_mod_cast hn.ne' : (N : ℝ) ≠ 0)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (log_nonneg hr))

theorem heat_logOffset_le {N : ℕ} (hn : 0 < N) {P : ℂ[X]} (hp : P ≠ 0)
    (hd : P.natDegree ≤ N) (τ : ℂ) {b : ℝ} (hb : 0 < b) (ht : ‖τ‖ ≤ b^2) :
    logOffset N P (heat N τ P) ≤ 2*log 2 + log (1+b) := by
  rw [logOffset, div_le_iff₀ (by exact_mod_cast hn : 0 < (N : ℝ))]
  have h := heat_logMahler_bound hn hp (heat_ne_zero _ hp τ) zero_lt_one hb ht
  have hg := log_growth_le hn hp hd (show 1 ≤ 1+b by linarith)
  have hn₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hd₁ : (P.natDegree : ℝ) ≤ N := by exact_mod_cast hd
  have hl := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  nlinarith [mul_le_mul_of_nonneg_right hn₁ hl, mul_le_mul_of_nonneg_right hd₁ hl]

theorem heat_logOffset_abs_le {N : ℕ} (hn : 0 < N) {P : ℂ[X]} (hp : P ≠ 0)
    (hd : P.natDegree ≤ N) (τ : ℂ) {b : ℝ} (hb : 0 < b) (ht : ‖τ‖ ≤ b^2) :
    |logOffset N P (heat N τ P)| ≤ 2*log 2 + log (1+b) := by
  have h := heat_logOffset_le hn (heat_ne_zero _ hp τ)
    ((heat_natDegree_preserved N P τ).le.trans hd) (-τ) hb (by simpa using ht)
  rw [heat_inverse τ hd, logOffset, ← neg_sub (log (radialMahler (heat N τ P) 1)) _, neg_div] at h
  exact abs_le.mpr ⟨neg_le.mp h, heat_logOffset_le hn hp hd τ hb ht⟩

theorem Prepares.derivative_offsets_bounded {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : t < 1)
    (hk₀ : Tendsto (fun n => (k n : ℝ)/n) atTop (𝓝 t)) :
    ∃ A B : ℝ, ∀ᶠ n in atTop, logOffset n (P n) (macDerivative (k n) (P n)) ∈ Icc A B := by
  obtain ⟨r, hr, hw⟩ := hp.derivative_noncollapse k hk ht hk₀ 0 le_rfl
  refine ⟨-(log 2+log r), log 8, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hw] with n hn hs
  obtain ⟨w, hnorm, hbig⟩ := hs
  simp only [mul_zero, exp_zero, one_mul] at hbig
  let Q := macDerivative (k n) (P n)
  have hq : Q ≠ 0 := by
    intro e
    change _ < ‖Q.eval w‖ at hbig
    rw [e, eval_zero, norm_zero] at hbig
    exact (radialMahler_pos (hp.1 n).1 zero_lt_one).asymm hbig
  have hd : Q.natDegree ≤ n := by simp [Q, macDerivative_natDegree, (hp.1 n).2]
  have hg := log_growth_le hn hq hd hr.le
  have hc := log_le_log (radialMahler_pos (hp.1 n).1 zero_lt_one)
    (hbig.le.trans (eval_le_radialMahler Q (zero_lt_one.trans hr) hnorm.le))
  rw [log_mul (by positivity) (radialMahler_pos hq (zero_lt_one.trans hr)).ne', log_pow] at hc
  have hu := log_le_log (radialMahler_pos hq zero_lt_one) (radialMahler_derivative_one (P n)
    (by simpa [(hp.1 n).2] using hk n))
  rw [log_mul (by positivity) (radialMahler_pos (hp.1 n).1 zero_lt_one).ne', log_pow, (hp.1 n).2] at hu
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  change -(log 2+log r) ≤ (log (radialMahler Q 1)-log (radialMahler (P n) 1))/n ∧
    (log (radialMahler Q 1)-log (radialMahler (P n) 1))/n ≤ log 8
  rw [le_div_iff₀ hn₀, div_le_iff₀ hn₀]
  have hd' : (Q.natDegree : ℝ) ≤ n := by exact_mod_cast hd
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hd' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · linarith

end ZeroEvolution
