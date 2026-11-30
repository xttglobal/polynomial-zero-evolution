/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace ZeroEvolution.CircleGridLimits

open Filter MeasureTheory
open scoped Topology

/-- Riemann sums at the grid of phases, with the endpoints identified when
the test is periodic. -/
theorem grid_average (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (j / (n : ℝ))) / n)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0 : ℝ) 1)
      hf.continuousOn) (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ] with n hn hmesh
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let a (k : ℕ) : ℝ := k / (n : ℝ)
  have hwidth (k : ℕ) : a (k+1) - a k = 1/n := by dsimp [a]; push_cast; ring
  have htotal := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    (fun k _ => hf.intervalIntegrable (μ := volume) (a k) (a (k+1)))
  have hstep (k : ℕ) (hk : k ∈ Finset.range n) :
      ‖f (a k) / n - ∫ t in a k..a (k+1), f t‖ ≤ (ε/2) * (1/n) := by
    have hkn : k+1 ≤ n := Finset.mem_range.mp hk
    have hlast : a (k+1) ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hkn)
    have hfirst : 0 ≤ a k := by dsimp [a]; positivity
    have hpos : 0 < a (k+1) - a k := by rw [hwidth]; positivity
    have hpoint : ∀ t ∈ Set.uIoc (a k) (a (k+1)), ‖f (a k) - f t‖ ≤ ε/2 := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have ht' := hmod (a k) ⟨hfirst, by linarith⟩ t
        ⟨hfirst.trans ht.1.le, ht.2.trans hlast⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.1] : a k - t ≤ 0)] at ht'
      exact (ht' (by linarith [ht.2, hwidth k])).le
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, abs_of_pos hpos, hwidth] at h
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using h
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a n = 1 := by simp [a, hn'.ne']
  rw [h0, h1] at htotal
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← htotal, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, (ε/2) * (1/n) := Finset.sum_le_sum hstep
    _ < ε := by simp [nsmul_eq_mul]; field_simp; nlinarith

/-- Consequently every continuous test of equally spaced roots converges
to its angular integral on the specified circle. -/
theorem circle_average (r : ℝ) (f : ℂ → ℝ) (hf : Continuous f) :
    let point (t : ℝ) : ℂ := r * Complex.exp (2 * Real.pi * t * Complex.I)
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (point (j / (n : ℝ)))) / n)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, f (point t))) := by
  dsimp only
  apply grid_average
  exact hf.comp (by fun_prop)

end ZeroEvolution.CircleGridLimits
