/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleMeans
import ZeroEvolution.GridMeasures
import ZeroEvolution.HeatDisk
import ZeroEvolution.HeatInverse
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.ScaleRoots

noncomputable section
open Polynomial MeasureTheory Real Filter Metric
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

/-- The Mahler measure on a circle of radius r, without taking a logarithm. -/
def radialMahler (P : ℂ[X]) (r : ℝ) :=
  r ^ P.natDegree * (P.scaleRoots (r : ℂ)⁻¹).mahlerMeasure

theorem radialMahler_pos {P : ℂ[X]} (hp : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < radialMahler P r :=
  mul_pos (pow_pos hr _) (mahlerMeasure_pos_of_ne_zero (scaleRoots_ne_zero hp _))

theorem radialMahler_product (P : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    radialMahler P r = ‖P.leadingCoeff‖ * (P.roots.map (fun a => max r ‖a‖)).prod := by
  have hu : IsUnit (r : ℂ)⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero (by exact_mod_cast hr.ne'))
  unfold radialMahler
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, leadingCoeff_scaleRoots, roots_scaleRoots _ hu,
    Multiset.map_map, mul_left_comm, ← (IsAlgClosed.card_roots_eq_natDegree : P.roots.card = P.natDegree)]
  congr 1
  generalize P.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have fact : r * max 1 ‖(r:ℂ)⁻¹*a‖ = max r ‖a‖ := by
      rw [mul_max_of_nonneg _ _ hr.le, mul_one, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Function.comp_apply,
      pow_succ]
    rw [← ih, ← fact]
    simp only [Function.comp_def]
    ring

private theorem scaled_coeff (P : ℂ[X]) {r : ℝ} (hr : 0 < r) {i : ℕ} (hi : i ≤ P.natDegree) :
    r ^ P.natDegree * ‖(P.scaleRoots (r : ℂ)⁻¹).coeff i‖ = ‖P.coeff i‖ * r^i := by
  rw [coeff_scaleRoots, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, inv_pow]
  nth_rw 1 [← Nat.sub_add_cancel hi, pow_add]
  field_simp

theorem coeff_mul_pow_le_radialMahler (P : ℂ[X]) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    ‖P.coeff i‖ * r^i ≤ 2^P.natDegree * radialMahler P r := by
  by_cases hi : i ≤ P.natDegree
  · rw [← scaled_coeff _ hr hi, radialMahler, mul_left_comm]
    gcongr
    have he := (P.scaleRoots (r:ℂ)⁻¹).norm_coeff_le_choose_mul_mahlerMeasure i
    rw [natDegree_scaleRoots] at he
    exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow _ _)
      (mahlerMeasure_nonneg _))
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi), norm_zero, zero_mul, radialMahler]
    positivity [mahlerMeasure_nonneg (P.scaleRoots (r : ℂ)⁻¹)]

theorem radialMahler_le_sum_coeff (P : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    radialMahler P r ≤ ∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖ * r^i := by
  unfold radialMahler
  grw [mahlerMeasure_le_sum_norm_coeff]
  rw [sum_over_range _ (fun _ => norm_zero), natDegree_scaleRoots, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => (scaled_coeff P hr (by simpa using hi)).le)

theorem eval_le_radialMahler (P : ℂ[X]) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖P.eval z‖ ≤ 2^P.natDegree * radialMahler P r := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul, radialMahler_product _ hr,
    mul_left_comm, ← (IsAlgClosed.card_roots_eq_natDegree : P.roots.card = P.natDegree)]
  gcongr
  generalize P.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have he : ‖z-a‖ ≤ 2*max r ‖a‖ := by
      have := norm_sub_le z a
      linarith [le_max_left r ‖a‖, le_max_right r ‖a‖]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul]
    calc
      _ ≤ (2*max r ‖a‖) * (2^s.card*(s.map (fun a => max r ‖a‖)).prod) :=
        mul_le_mul he ih (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem unit_mahler_le (P : ℂ[X]) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) :
    P.mahlerMeasure ≤ 1 := by
  by_cases hp : P = 0
  · simp [hp]
  rw [mahlerMeasure, if_pos hp, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  apply circleAverage_mono_on_of_le_circle
  · exact (analyticOnNhd_id.aeval_polynomial P).meromorphicOn.circleIntegrable_log_norm
  · intro z hz
    have he : ‖P.eval z‖ ≤ 1 := h z (by simpa [Metric.mem_sphere, dist_zero_right] using hz)
    exact Real.log_nonpos (norm_nonneg _) he

/-- Root-product lower bound for the supremum on a circle, including M < 1. -/
theorem radialMahler_le_of_sphere (P : ℂ[X]) {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖P.eval z‖ ≤ M) : radialMahler P r ≤ M := by
  let q := P.scaleRoots (r:ℂ)⁻¹
  let c := r^P.natDegree / M
  have hc : 0 < c := div_pos (pow_pos hr _) hM
  have hq := unit_mahler_le (C (c : ℂ) * q) (by
    intro z hz
    have he := scaleRoots_eval_mul P ((r:ℂ)*z) (r:ℂ)⁻¹
    rw [inv_mul_cancel_left₀ (by exact_mod_cast hr.ne')] at he
    have hn := h ((r:ℂ)*z) (by simp [hz, Complex.norm_real, abs_of_pos hr])
    simp only [eval_mul, eval_C, q, he, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hc, inv_pow, c]
    field_simp
    nlinarith [pow_pos hr P.natDegree])
  rw [mahlerMeasure_mul, mahlerMeasure_const, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc] at hq
  change r^P.natDegree / M * q.mahlerMeasure ≤ 1 at hq
  rw [div_mul_eq_mul_div, div_le_one hM] at hq
  exact hq

theorem radialMahler_heat_le {N : ℕ} (hN : 0 < N) {P : ℂ[X]} (hp : P ≠ 0)
    (τ : ℂ) {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hτ : ‖τ‖ ≤ b^2) :
    radialMahler (heat N τ P) r ≤ 2*(2^P.natDegree * radialMahler P (r+b)) := by
  have hrb := add_pos hr hb
  have hm := radialMahler_pos hp hrb
  apply radialMahler_le_of_sphere _ hr (by positivity)
  intro w hw
  apply heat_disk_bound hN τ w P hb hτ (by positivity)
  intro z hz
  apply eval_le_radialMahler _ hrb
  rw [mem_sphere, dist_eq_norm] at hz
  have := norm_add_le (z-w) w
  rwa [sub_add_cancel, hz, hw, add_comm] at this

end ZeroEvolution
