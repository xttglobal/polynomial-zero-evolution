/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferInput

noncomputable section
open MeasureTheory Filter Polynomial
open scoped Topology NNReal
namespace ZeroEvolution

def retainedDegree (q : ℝ≥0) (k : ℕ) := ⌈(k:ℝ)/(1+2*(q:ℝ))⌉₊

def augmentedPreparation (q : ℝ≥0) (A : ℂ) (P : ℕ → ℂ[X]) (k : ℕ) :=
  (X-C A)^(k-retainedDegree q k)*P (retainedDegree q k)

private theorem retainedDegree_le (q : ℝ≥0) (k : ℕ) : retainedDegree q k ≤ k := by
  apply Nat.ceil_le.mpr
  exact div_le_self (by positivity) (by linarith [q.coe_nonneg])

theorem retainedDegree_schedule {q : ℝ≥0} (hq : 1 ≤ q) (n : ℕ) :
    retainedDegree q (n+2*⌊(q:ℝ)*n⌋₊) = n := by
  by_cases hn : n=0
  · simp [hn,retainedDegree]
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  apply (Nat.ceil_eq_iff hn).mpr
  rw [Nat.cast_sub hn',Nat.cast_one, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    lt_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · nlinarith [Nat.lt_floor_add_one ((q:ℝ)*n)]
  · nlinarith [Nat.floor_le (show 0 ≤ (q:ℝ)*n by positivity)]

theorem augmentedPreparation_schedule {q : ℝ≥0} (hq : 1 ≤ q) (A : ℂ) (P : ℕ → ℂ[X]) (n : ℕ) :
    augmentedPreparation q A P (n+2*⌊(q:ℝ)*n⌋₊) = augmented A ⌊(q:ℝ)*n⌋₊ (P n) := by
  simp [augmentedPreparation,retainedDegree_schedule hq,augmented]

theorem derivativeOrder_schedule {q : ℝ≥0} (n : ℕ) :
    ⌊((q:ℝ)/(1+2*q))*(n+2*⌊(q:ℝ)*n⌋₊:ℕ)⌋₊ = ⌊(q:ℝ)*n⌋₊ := by
  let m := ⌊(q:ℝ)*n⌋₊
  have hl : (m:ℝ) ≤ (q:ℝ)*n := Nat.floor_le (by positivity)
  have hu : (q:ℝ)*n < m+1 := Nat.lt_floor_add_one _
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  constructor <;> field_simp <;> nlinarith [q.coe_nonneg]

theorem augmentedPreparation_prepares {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (q : ℝ≥0) (A : ℂ) : Prepares (augmentedPreparation q A P) ((1+2*q)⁻¹ • (μ+(2*q) • point A)) := by
  let l := retainedDegree q
  let b : ℝ≥0 := (1+2*q)⁻¹
  have hle (k : ℕ) : l k ≤ k := retainedDegree_le q k
  have bpos : 0 < (b:ℝ) := by dsimp [b];positivity
  have hratio : Tendsto (fun k : ℕ => (l k:ℝ)/k) atTop (𝓝 (b:ℝ)) := by
    simpa only [Function.comp_def,l,retainedDegree,b,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_one,
      NNReal.coe_ofNat,div_eq_inv_mul] using
      (tendsto_nat_ceil_mul_div_atTop bpos.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto l atTop atTop := degree_atTop_of_fraction bpos hratio
  have h₁ : Tendsto (fun k : ℕ => (l k:ℝ≥0)/k) atTop (𝓝 b) :=
    NNReal.tendsto_coe.mp (by simpa using hratio)
  have h₂ : Tendsto (fun k : ℕ => ((k-l k:ℕ):ℝ≥0)/k) atTop (𝓝 (b*(2*q))) := by
    apply NNReal.tendsto_coe.mp
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hratio
    have e : 1-(b:ℝ) = ((b*(2*q):ℝ≥0):ℝ) := by
      dsimp [b];push_cast;field_simp;ring
    rw [← e]
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    change 1-(l k:ℝ)/k = (((k-l k:ℕ):ℝ≥0):ℝ)/k
    rw [NNReal.coe_natCast,Nat.cast_sub (hle k),sub_div,div_self (show (k:ℝ) ≠ 0 by exact_mod_cast hk.ne')]
  have hX := (monic_X_sub_C A).ne_zero
  constructor
  · intro k
    exact ⟨mul_ne_zero (pow_ne_zero _ hX) (hp.1 _).1,by
      rw [augmentedPreparation,natDegree_mul (pow_ne_zero _ hX) (hp.1 _).1,natDegree_pow,
        natDegree_X_sub_C,mul_one,(hp.1 _).2,Nat.sub_add_cancel (hle k)]⟩
  · rw [smul_add,smul_smul]
    apply ((h₁.smul (hp.2.comp ht)).add (h₂.smul (tendsto_const_nhds (x := point A)))).congr'
    filter_upwards [eventually_gt_atTop 0,ht.eventually_gt_atTop 0] with k hk hl
    change _ + _ = zeroMeasure k ((X-C A)^(k-l k)*P (l k))
    have hl' : (l k:ℝ≥0) ≠ 0 := by exact_mod_cast hl.ne'
    have hk' : (k:ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [zeroMeasure,roots_mul (mul_ne_zero (pow_ne_zero _ hX) (hp.1 _).1),roots_pow,roots_X_sub_C,
      counting_add,counting_singleton_nsmul,smul_add,smul_smul,Function.comp_apply]
    rw [add_comm]
    congr 1 <;> congr 1 <;> field_simp

end ZeroEvolution
