/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleWitness
import Mathlib.Data.Nat.Choose.Central

noncomputable section
open Filter MeasureTheory Polynomial Real
open scoped Topology NNReal
namespace ZeroEvolution

/-- Polynomial used in the repeated-zero construction, indexed by the old degree. -/
def augmented (A : ℂ) (m : ℕ) (P : ℂ[X]) := (X-C A)^(2*m) * P

theorem augmented_natDegree {P : ℂ[X]} (hp : P ≠ 0) (A : ℂ) (m : ℕ) :
    (augmented A m P).natDegree = P.natDegree + 2*m := by
  have h := (monic_X_sub_C A).ne_zero
  simp [augmented, natDegree_mul (pow_ne_zero _ h) hp, natDegree_pow, add_comm, h]

theorem counting_singleton_nsmul (z : ℂ) (k : ℕ) :
    counting (k • ({z} : Multiset ℂ)) = (k : ℝ≥0) • point z := by
  induction k with
  | zero => simp [counting]
  | succ k ih => rw [succ_nsmul, counting_add, ih, Nat.cast_succ, add_smul, one_smul]; simp [counting]

theorem augmented_measure {P : ℂ[X]} (hp : P ≠ 0) (A : ℂ) {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    zeroMeasure (n+2*m) (augmented A m P) =
      (1+2*((m:ℝ≥0)/n))⁻¹ • (zeroMeasure n P + (2*((m:ℝ≥0)/n)) • point A) := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have hsum : (n:ℝ≥0) + 2*m ≠ 0 := by positivity
  have h := (monic_X_sub_C A).ne_zero
  simp only [zeroMeasure, augmented, roots_mul (mul_ne_zero (pow_ne_zero _ h) hp), roots_pow,
    roots_X_sub_C, counting_add, counting_singleton_nsmul, smul_add, smul_smul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [add_comm]
  congr 1 <;> congr 1 <;> field_simp <;> ring

theorem augmented_weak_limit {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (A : ℂ) {q : ℝ≥0} {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ≥0)/n) atTop (𝓝 q)) :
    Tendsto (fun n => zeroMeasure (n+2*m n) (augmented A (m n) (P n))) atTop
      (𝓝 ((1+2*q)⁻¹ • (μ+(2*q) • point A))) := by
  have hd := tendsto_const_nhds (x := (2:ℝ≥0)) |>.mul hm
  have hi := ((tendsto_const_nhds (x := (1:ℝ≥0))).add hd).inv₀ (by positivity)
  apply (hi.smul (hp.2.add (hd.smul (tendsto_const_nhds (x := point A))))).congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (augmented_measure (hp.1 n).1 A hn (m n)).symm

/-- Both limits use the original scaling; the derivative order divided by the
new degree is q/(1+2q). -/
theorem augmented_fraction {q : ℝ} (hq : 0 ≤ q) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 q)) :
    Tendsto (fun n => (m n : ℝ)/(n+2*(m n : ℝ))) atTop (𝓝 (q/(1+2*q))) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := (2:ℝ))).mul hm))
  apply (hm.div h (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp

/-- Exponential rate of the exact angular normalization, including rounded m. -/
theorem centralBinom_log_rate {q : ℝ} (hq : 0 < q) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 q)) :
    Tendsto (fun n => Real.log ((m n).centralBinom : ℝ)/n) atTop (𝓝 (q*Real.log 4)) := by
  have htop := degree_atTop_of_fraction hq hm
  have hlog : Tendsto (fun k : ℕ => Real.log (k:ℝ)/k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := (hlog.comp htop).mul hm
  have hmain := hm.mul_const (Real.log 4)
  have hlow := hmain.sub hsmall
  simp only [zero_mul, sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hmain
  · filter_upwards [htop.eventually_ge_atTop 4, eventually_gt_atTop 0] with n h4 hn
    have hm0 : 0 < (m n : ℝ) := by exact_mod_cast (by omega : 0 < m n)
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have hc : 0 < ((m n).centralBinom : ℝ) := by exact_mod_cast (m n).centralBinom_pos
    have h₁ : (4:ℝ)^(m n) ≤ (m n : ℝ)*((m n).centralBinom : ℝ) := by
      exact_mod_cast (Nat.four_pow_lt_mul_centralBinom _ h4).le
    have h₂ := Real.log_le_log (by positivity) h₁
    rw [Real.log_pow, Real.log_mul hm0.ne' hc.ne'] at h₂
    dsimp
    field_simp
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hc : 0 < ((m n).centralBinom : ℝ) := by exact_mod_cast (m n).centralBinom_pos
    have h₁ : ((m n).centralBinom : ℝ) ≤ (4:ℝ)^(m n) := by exact_mod_cast Nat.centralBinom_le_four_pow _
    have h₂ := Real.log_le_log hc h₁
    rw [Real.log_pow] at h₂
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    exact h₂

end ZeroEvolution
