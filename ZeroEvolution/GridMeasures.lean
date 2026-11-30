/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Measures
import ZeroEvolution.CircleGridLimits
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
open Filter MeasureTheory Polynomial Set
open scoped Topology NNReal BoundedContinuousFunction
namespace ZeroEvolution

def unitAt (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

theorem continuous_unitAt : Continuous unitAt := by unfold unitAt; fun_prop

@[simp] theorem norm_unitAt (t : ℝ) : ‖unitAt t‖ = 1 := by
  simp [unitAt, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

def gridPoints (n : ℕ) (c : ℂ) : Multiset ℂ :=
  (Multiset.range n).map fun i : ℕ => c * unitAt (i / (n : ℝ))

theorem nthRoots_eq_gridPoints {n : ℕ} (hn : n ≠ 0) (c : ℂ) :
    nthRoots n (c^n) = gridPoints n c := by
  rw [IsPrimitiveRoot.nthRoots_eq (Complex.isPrimitiveRoot_exp n hn) rfl]
  unfold gridPoints
  congr 1
  funext i
  rw [← Complex.exp_nat_mul, mul_comm _ c]
  congr 2
  push_cast [unitAt]
  ring

def angular (c : ℂ) : FiniteMeasure ℂ :=
  FiniteMeasure.map (⟨volume.restrict (Ioc (0 : ℝ) 1), by
    constructor
    simp [Real.volume_Ioc]⟩ : FiniteMeasure ℝ) (fun t => c * unitAt t)

theorem integral_angular (f : ℂ →ᵇ ℝ) (c : ℂ) :
    ∫ z, f z ∂(angular c) = ∫ t in (0 : ℝ)..1, f (c * unitAt t) := by
  rw [angular, FiniteMeasure.toMeasure_map, integral_map (show AEMeasurable (fun t => c * unitAt t) _ from (continuous_const.mul continuous_unitAt).aemeasurable)
    f.continuous.aestronglyMeasurable, intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem integral_counting (f : ℂ →ᵇ ℝ) (s : Multiset ℂ) :
    ∫ z, f z ∂(counting s) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons a s ih =>
    simp only [counting, Multiset.map_cons, Multiset.sum_cons]
    change (∫ z, f z ∂((point a + counting s : FiniteMeasure ℂ) : Measure ℂ)) = _
    rw [FiniteMeasure.toMeasure_add, integral_add_measure (f.integrable _) (f.integrable _), ih]
    simp [point]

theorem integral_grid (f : ℂ →ᵇ ℝ) (n : ℕ) (c : ℂ) :
    ∫ z, f z ∂((n : ℝ≥0)⁻¹ • counting (gridPoints n c) : FiniteMeasure ℂ) =
      (∑ i ∈ Finset.range n, f (c * unitAt (i / (n : ℝ)))) / n := by
  rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, integral_counting]
  simp [gridPoints, Multiset.map_map, Finset.sum, NNReal.smul_def, smul_eq_mul, div_eq_inv_mul, Function.comp_def]

/-- Weak convergence of a rotating and dilating grid along any diverging degree schedule. -/
theorem grid_weak_limit {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {c : ℕ → ℂ} {r : ℝ} (hc : Tendsto c atTop (𝓝 (r : ℂ))) :
    Tendsto (fun i => (n i : ℝ≥0)⁻¹ • counting (gridPoints (n i) (c i)))
      atTop (𝓝 (angular r)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [integral_grid, integral_angular]
  have hfixed := (CircleGridLimits.circle_average r f f.continuous).comp hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) (‖(r : ℂ)‖+1)).uniformContinuousOn_of_continuous
      f.continuous.continuousOn) (ε/3) he
  filter_upwards [Metric.tendsto_nhds.mp hc (min δ 1) (lt_min hδ zero_lt_one),
    Metric.tendsto_nhds.mp hfixed (ε/3) he, hn.eventually_gt_atTop 0] with i hi hfi hni
  rw [lt_min_iff] at hi
  have hni' : 0 < (n i : ℝ) := by exact_mod_cast hni
  have hpt (t : ℝ) : ‖f (c i * unitAt t) - f (r * unitAt t)‖ ≤ ε/3 := by
    apply le_of_lt
    apply hmod
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_unitAt, mul_one]
      linarith [norm_sub_norm_le (c i) (r : ℂ), show ‖c i - r‖ < 1 from by simpa [dist_eq_norm] using hi.2]
    · simp [Metric.mem_closedBall]
    · simpa [dist_eq_norm, ← sub_mul] using hi.1
  let A (c : ℂ) := ∑ j ∈ Finset.range (n i), f (c * unitAt (j / (n i : ℝ)))
  have hA : ‖A (c i) - A r‖ ≤ n i * (ε/3) := by
    unfold A
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le ..).trans (le_trans (Finset.sum_le_sum fun j _ => hpt _) (by simp))
  have hab : dist (A (c i) / n i) (A r / n i) ≤ ε/3 := by
    rw [dist_eq_norm, ← sub_div, norm_div, Real.norm_natCast, div_le_iff₀ hni']
    simpa [mul_comm] using hA
  change dist (A r / n i) (∫ t in (0:ℝ)..1, f (r * unitAt t)) < ε/3 at hfi
  exact (dist_triangle _ (A r / n i) _).trans_lt ((add_le_add hab hfi.le).trans_lt (by linarith))

end ZeroEvolution
