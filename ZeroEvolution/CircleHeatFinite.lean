/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleWitness
import ZeroEvolution.TightnessRadial
import ZeroEvolution.HermiteZeros

noncomputable section
open Polynomial Filter Complex Finset
open scoped Topology
namespace ZeroEvolution

theorem heat_sub (n : ℕ) (τ : ℂ) (P Q : ℂ[X]) : heat n τ (P-Q) = heat n τ P - heat n τ Q := by
  simp only [heat, iterate_derivative_sub, mul_sub, sum_sub_distrib]

theorem heat_add (n : ℕ) (τ : ℂ) (P Q : ℂ[X]) : heat n τ (P+Q) = heat n τ P + heat n τ Q := by
  simp only [heat, iterate_map_add derivative, mul_add, sum_add_distrib]

private theorem mahler_unit_roots {P : ℂ[X]} (hm : P.Monic) (hr : ∀ a ∈ P.roots, ‖a‖ = 1) :
    radialMahler P 1 = 1 := by
  rw [radialMahler_product _ zero_lt_one, hm.leadingCoeff, norm_one, one_mul]
  have he : P.roots.map (fun a => max 1 ‖a‖) = P.roots.map (fun _ => (1:ℝ)) :=
    Multiset.map_congr rfl fun a ha => by simp [hr a ha]
  simp [he]

theorem baseline_mahler (n : ℕ) : radialMahler (baselineGrid 1 n) 1 = 1 := by
  apply mahler_unit_roots _ (baseline_data zero_lt_one n).2.2.2
  by_cases hn : n = 0
  · simp [baselineGrid, hn]
  · rw [baselineGrid, if_neg hn]
    exact monic_X_pow_sub_C _ hn

theorem twoGrids_mahler (n j : ℕ) : radialMahler (twoGrids 1 n j) 1 = 1 := by
  by_cases hj : 0 < j ∧ j < n
  · apply mahler_unit_roots _ (twoGrids_data zero_lt_one n j).2.2.2
    rw [twoGrids, if_pos hj, CircleDifferentiation.gridPair]
    exact (monic_X_pow_sub_C _ hj.1.ne').mul (monic_X_pow_sub_C _ (Nat.sub_pos_of_lt hj.2).ne')
  · simpa [twoGrids,hj] using baseline_mahler n

theorem baseline_heat_eval {n : ℕ} (hn : n ≠ 0) (h : ℝ) (z : ℂ) :
    (heat n (-h) (baselineGrid 1 n)).eval z = hermiteValue n h n z - 1 := by
  simp [baselineGrid,hn, heat_sub, heat_of_natDegree_le_one, hermiteValue]

theorem twoGrids_heat_eval {n j : ℕ} (hj : 0 < j) (hn : j < n) (h : ℝ) (z : ℂ) :
    (heat n (-h) (twoGrids 1 n j)).eval z = hermiteValue n h n z -
      gridPhase n^(n-j)*hermiteValue n h j z - hermiteValue n h (n-j) z + gridPhase n^(n-j) := by
  let b := gridPhase n^(n-j)
  have H : twoGrids 1 n j = X^n-C b*X^j-X^(n-j)+C b := by
    rw [twoGrids, if_pos ⟨hj,hn⟩, CircleDifferentiation.gridPair]
    simp only [Complex.ofReal_one, one_pow, one_mul, map_one]
    have hpow : (X:ℂ[X])^n = X^j*X^(n-j) := by rw [← pow_add, Nat.add_sub_of_le hn.le]
    rw [hpow]
    ring
  rw [H, heat_add, heat_sub, heat_sub, heat_C_mul, heat_of_natDegree_le_one _ _ (C b) (by simp)]
  simp [hermiteValue, b]

end ZeroEvolution
