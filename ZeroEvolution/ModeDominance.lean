/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid.Defs

noncomputable section
open Complex Filter Finset
open scoped Topology
namespace ZeroEvolution

/-- Exponential size of one term, including an exactly vanishing term. -/
def exponentialSize (n : ℕ) (z : ℂ) : ℝ := ‖z‖ ^ (n:ℝ)⁻¹

private theorem size_pow {n : ℕ} (hn : n ≠ 0) (z : ℂ) : exponentialSize n z ^ n = ‖z‖ := by
  rw [exponentialSize, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr hn), Real.rpow_one]

theorem exponentialSize_of_log {a : ℕ → ℂ} {H : ℝ}
    (hn : ∀ᶠ n in atTop, a n ≠ 0)
    (ha : Tendsto (fun n => Real.log ‖a n‖/n) atTop (𝓝 H)) :
    Tendsto (fun n => exponentialSize n (a n)) atTop (𝓝 (Real.exp H)) := by
  apply (Real.continuous_exp.continuousAt.tendsto.comp ha).congr'
  filter_upwards [hn] with n hn
  simp [exponentialSize, Real.rpow_def_of_pos (norm_pos_iff.mpr hn), div_eq_mul_inv]

private theorem ratio_vanishes {a b : ℕ → ℂ} {A B : ℝ}
    (ha : Tendsto (fun n => exponentialSize n (a n)) atTop (𝓝 A))
    (hb : Tendsto (fun n => exponentialSize n (b n)) atTop (𝓝 B)) (hlt : A < B) :
    Tendsto (fun n => a n/b n) atTop (𝓝 0) := by
  have ha₀ : 0 ≤ A := ge_of_tendsto ha (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hb₀ : 0 < B := ha₀.trans_lt hlt
  obtain ⟨q,hq,hq'⟩ := exists_between ((div_lt_one hb₀).mpr hlt)
  have hq₀ := (div_nonneg ha₀ hb₀.le).trans_lt hq
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq')
  filter_upwards [(ha.div hb hb₀.ne').eventually_lt_const hq, eventually_gt_atTop 0] with n hn hpos
  rw [← size_pow hpos.ne' (a n/b n)]
  apply pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) _ _
  simpa [exponentialSize, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _)] using hn.le

/-- A strictly dominant term in a finite sum controls its limit along the
entire sequence. All other terms may include zeros or arbitrary phases. -/
theorem exponentialSize_sum_of_unique_max {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (A : ι → ℕ → ℂ) (H : ι → ℝ) (k : ι) (hk : k ∈ S) (hpos : 0 < H k)
    (hs : ∀ i ∈ S, Tendsto (fun n => exponentialSize n (A i n)) atTop (𝓝 (H i)))
    (hstrict : ∀ i ∈ S.erase k, H i < H k) :
    Tendsto (fun n => exponentialSize n (∑ i ∈ S, A i n)) atTop (𝓝 (H k)) := by
  have hk' := hs k hk
  have hne : ∀ᶠ n in atTop, A k n ≠ 0 := by
    filter_upwards [hk'.eventually_const_lt hpos, eventually_gt_atTop 0] with n hn hn'
    intro e
    simp [exponentialSize, e, hn'.ne'] at hn
  let r n := 1 + ∑ i ∈ S.erase k, A i n / A k n
  have hlim : Tendsto r atTop (𝓝 1) := by
    have h := tendsto_finsetSum (S.erase k) (fun i hi =>
      ratio_vanishes (hs i (mem_of_mem_erase hi)) hk' (hstrict i hi))
    simpa [r] using h.const_add 1
  have ht : Tendsto (fun n => exponentialSize n (r n)) atTop (𝓝 1) := by
    have h := hlim.norm.rpow tendsto_inv_atTop_nhds_zero_nat (Or.inl (by norm_num : ‖(1:ℂ)‖ ≠ 0))
    simpa [exponentialSize] using h
  apply (by simpa using hk'.mul ht : Tendsto (fun n => exponentialSize n (A k n)*exponentialSize n (r n))
    atTop (𝓝 (H k))).congr'
  filter_upwards [hne] with n hn
  have he : A k n * r n = ∑ i ∈ S, A i n := by
    dsimp only [r]
    rw [mul_add, mul_one, Finset.mul_sum]
    simpa [hn, mul_div_cancel_left₀, mul_comm (A k n)] using
      (add_sum_erase S (fun i => A i n) hk)
  rw [← he]
  simp [exponentialSize, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

end ZeroEvolution
