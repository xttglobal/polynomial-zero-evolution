/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Heat

noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology
namespace ZeroEvolution

/-- Substitution that multiplies every root by c when c is nonzero. -/
def scaleInput (c : ℂ) (P : ℂ[X]) := P.comp (C c⁻¹ * X)

private theorem iter_scale (c : ℂ) (P : ℂ[X]) (k : ℕ) :
    derivative^[k] (scaleInput c P) = C (c⁻¹^k) * scaleInput c (derivative^[k] P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, pow_succ, map_mul, mul_assoc,
      Function.iterate_succ_apply']
    simp [scaleInput, derivative_comp, derivative_C_mul]

/-- Rotation and homothety act quadratically on heat time. -/
theorem heat_scale (N : ℕ) (τ c : ℂ) (P : ℂ[X]) :
    heat N τ (scaleInput c P) = scaleInput c (heat N (τ/c^2) P) := by
  simp only [heat, iter_scale, scaleInput, sum_comp, C_mul_comp]
  apply Finset.sum_congr rfl
  intro j hj
  change C _ * derivative^[2*j] (scaleInput c P) = _
  rw [iter_scale, ← mul_assoc, ← map_mul]
  congr 2
  rw [pow_mul]
  calc
    _ = ((τ/(2*N))*c⁻¹^2)^j / j.factorial := by rw [mul_pow]; ring
    _ = _ := by
      congr 2
      simp only [div_eq_mul_inv, inv_pow]
      ring

theorem counting_map (f : ℂ → ℂ) (hf : Measurable f) (s : Multiset ℂ) :
    (counting s).map f = counting (s.map f) := by
  induction s using Multiset.induction_on with
  | empty =>
    apply Subtype.ext
    simp [counting, FiniteMeasure.toMeasure_map]
  | cons b s ih =>
    simp only [counting, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [FiniteMeasure.map_add hf, ih]
    congr 1
    apply Subtype.ext
    exact Measure.map_dirac' hf b

theorem zeroMeasure_scale (N : ℕ) {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    zeroMeasure N (scaleInput c P) = (zeroMeasure N P).map (c * ·) := by
  have he := roots_comp_C_mul_X_add_C P c⁻¹ 0 (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))
  simp only [map_zero, add_zero, sub_zero, Ring.inverse_eq_inv, inv_inv] at he
  rw [zeroMeasure, scaleInput, he, zeroMeasure, FiniteMeasure.map_smul, counting_map _ (by fun_prop)]

@[simp] theorem scaleInput_inv {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    scaleInput c⁻¹ (scaleInput c P) = P := by
  simp [scaleInput, comp_assoc, hc, ← mul_assoc, ← map_mul]

theorem Prepares.scale {μ : FiniteMeasure ℂ} {P : ℕ → ℂ[X]} (hp : Prepares P μ)
    {c : ℂ} (hc : c ≠ 0) : Prepares (fun n => scaleInput c (P n)) (μ.map (c * ·)) := by
  constructor
  · intro n
    refine ⟨fun he => (hp.1 n).1 (by
      calc
        P n = scaleInput c⁻¹ (scaleInput c (P n)) := (scaleInput_inv hc _).symm
        _ = scaleInput c⁻¹ 0 := congrArg _ he
        _ = 0 := zero_comp), ?_⟩
    simp [scaleInput, natDegree_comp, hc, natDegree_C_mul, (hp.1 n).2]
  · simp only [zeroMeasure_scale _ hc]
    exact FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp.2 (by fun_prop)

/-- Convergence for a specific preparation transports both its output and its time. -/
theorem heat_limit_scale {Npol : ℕ → ℂ[X]} {ν : FiniteMeasure ℂ} {τ c : ℂ} (hc : c ≠ 0)
    (h : Tendsto (fun n => zeroMeasure n (heat n τ (Npol n))) atTop (𝓝 ν)) :
    Tendsto (fun n => zeroMeasure n (heat n (c^2*τ) (scaleInput c (Npol n)))) atTop
      (𝓝 (ν.map (c * ·))) := by
  simp only [heat_scale, mul_div_cancel_left₀ _ (pow_ne_zero _ hc), zeroMeasure_scale _ hc]
  exact FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (by fun_prop)

end ZeroEvolution
