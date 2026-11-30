/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferCanonicalRates
import ZeroEvolution.ContactDerivativeLimit

noncomputable section
open Polynomial Set Filter Metric Real MeasureTheory
open scoped Topology
namespace ZeroEvolution

/-- For the divided derivatives at two nearby orders the discarded binomial
factor is at least one. The Cauchy circle may be chosen uniformly on a
smaller disk centered at the original target. -/
theorem LocalExponentialRate.further_derivatives {P : ℕ → ℂ[X]} {k d : ℕ → ℕ} {M : ℕ → ℝ}
    {w : ℂ} {a : ℝ} (hM : ∀ i, 0 ≤ M i) (h : LocalExponentialRate d M (fun i z => (macDerivative (k i) (P i)).eval z) w a) :
    ∃ B : ℝ, 0 < B ∧ ∀ (j : ℕ → ℕ) (s : ℝ), 0 ≤ s →
      (∀ᶠ i in atTop, (j i:ℝ) ≤ s*d i) →
      LocalExponentialRate d M (fun i z => (macDerivative (k i+j i) (P i)).eval z) w (a+s*B) := by
  obtain ⟨r,hr,hh⟩ := h
  let ρ := min (1:ℝ) (r/2)
  have hρ : 0 < ρ := lt_min zero_lt_one (half_pos hr)
  have hlog : 0 ≤ -log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le (min_le_left ..))
  let B := 1-log ρ
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro j s hs hj
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hh,hj] with i hi hj'
  intro z hz
  let A := M i*exp ((d i:ℝ)*a)
  have hc := norm_taylor_coeff_le (P := macDerivative (k i) (P i)) (w := z) (M := A) hρ
    (fun v hv => hi v (mem_closedBall.mpr ((dist_triangle v z w).trans (by
      rw [mem_sphere.mp hv]; linarith [mem_closedBall.mp hz,min_le_right (1:ℝ) (r/2)])))) (j i)
  rw [taylor_macDerivative,macDerivative_coeff,norm_mul,Complex.norm_natCast] at hc
  rw [macDerivative_eval_taylor,Nat.add_comm (k i)]
  have hbin : (1:ℝ) ≤ (Nat.choose (j i+k i) (k i):ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left ..)
  apply ((le_mul_of_one_le_left (norm_nonneg _) hbin).trans hc).trans
  have heq : A/ρ^(j i)=M i*exp ((d i:ℝ)*a+(j i:ℝ)*(-Real.log ρ)) := by
    rw [Real.exp_add,mul_neg,Real.exp_neg,Real.exp_nat_mul (Real.log ρ) (j i),Real.exp_log hρ]
    dsimp [A]; ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hM i)
  dsimp [B]
  nlinarith [mul_le_mul_of_nonneg_right hj' hlog,mul_nonneg hs (Nat.cast_nonneg (d i) : (0:ℝ)≤d i)]

/-- Any larger fixed degree fraction may be realized by adding this many
further derivatives to an order that was sublinear. -/
theorem further_order_schedule {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 0)) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let j := fun n : ℕ => min (n-k n) ⌊s*n⌋₊
    (∀ n, k n+j n ≤ n) ∧ (∀ n, (j n:ℝ) ≤ s*n) ∧
    Tendsto (fun n => ((k n+j n:ℕ):ℝ)/n) atTop (𝓝 s) := by
  let j (n : ℕ) := min (n-k n) ⌊s*n⌋₊
  have hfloor : Tendsto (fun n : ℕ => (⌊s*n⌋₊:ℝ)/n) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs.le).comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ => ((k n:ℝ)+⌊s*n⌋₊)/n) atTop (𝓝 s) := by
    simpa only [add_div,zero_add] using ht.add hfloor
  refine ⟨fun n => by dsimp only; have := hk n; have := min_le_left (n-k n) ⌊s*n⌋₊; omega,
    fun n => (show (j n:ℝ) ≤ ⌊s*n⌋₊ by exact_mod_cast min_le_right ..).trans (Nat.floor_le (by positivity)),?_⟩
  apply hsum.congr'
  filter_upwards [hsum.eventually_lt_const hs',eventually_gt_atTop 0] with n hh hn
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have he : k n+⌊s*n⌋₊ < n := by
    have := (div_lt_iff₀ hp).mp hh
    exact_mod_cast (by simpa using this : (k n:ℝ)+(⌊s*n⌋₊:ℝ)<n)
  simp [j,min_eq_right (by omega : ⌊s*n⌋₊ ≤ n-k n),Nat.cast_add]

end ZeroEvolution
