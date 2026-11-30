/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology NNReal

namespace ZeroEvolution

def point (z : ℂ) : FiniteMeasure ℂ := ⟨Measure.dirac z, inferInstance⟩

/-- Each root, with its algebraic multiplicity, has mass one. -/
def counting (s : Multiset ℂ) : FiniteMeasure ℂ := (s.map point).sum

/-- The zero measure of `P` normalized by the initial degree `N`: each root, counted with
multiplicity, has mass `1/N` (§1). -/
def zeroMeasure (N : ℕ) (P : ℂ[X]) : FiniteMeasure ℂ :=
  (N : ℝ≥0)⁻¹ • counting P.roots

/-- `P` prepares `μ`: each `P N` is a nonzero polynomial of degree `N`, and the zero measures
of `P N` converge weakly to `μ` (§1). -/
def Prepares (P : ℕ → ℂ[X]) (μ : FiniteMeasure ℂ) : Prop :=
  (∀ N, P N ≠ 0 ∧ (P N).natDegree = N) ∧
  Tendsto (fun N => zeroMeasure N (P N)) atTop (𝓝 μ)

/-- The divided derivative `D_k P = P^(k)/k!` of §1. -/
def macDerivative (k : ℕ) (P : ℂ[X]) : ℂ[X] :=
  C (k.factorial : ℂ)⁻¹ * derivative^[k] P

@[simp] theorem counting_mass (s : Multiset ℂ) : (counting s).mass = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons a s ih =>
    have hpoint : (point a) Set.univ = 1 := by
      change ((Measure.dirac a) Set.univ).toNNReal = 1
      simp
    simp only [counting, Multiset.map_cons, Multiset.sum_cons, FiniteMeasure.mass]
    change (point a + counting s) Set.univ = _
    rw [FiniteMeasure.coeFn_add, Pi.add_apply, hpoint, ← FiniteMeasure.mass, ih]
    simp [add_comm]

@[simp] theorem zeroMeasure_mass (N : ℕ) (P : ℂ[X]) :
    (zeroMeasure N P).mass = (P.natDegree : ℝ≥0) / N := by
  change ((N : ℝ≥0)⁻¹ • counting P.roots) Set.univ = _
  rw [FiniteMeasure.smul_apply, ← FiniteMeasure.mass, counting_mass,
    IsAlgClosed.card_roots_eq_natDegree]
  simp [smul_eq_mul, div_eq_inv_mul]

/-- The coefficients of the `k`-th derivative divided by `k!`. -/
theorem surviving_coefficient (p : Polynomial ℂ) (i k : ℕ) :
    ((Polynomial.derivative^[k] p).coeff i) / (k.factorial : ℂ) =
      ((i+k).choose k : ℂ) * p.coeff (i+k) := by
  rw [Polynomial.coeff_iterate_derivative, Nat.descFactorial_eq_factorial_mul_choose,
    nsmul_eq_mul, Nat.cast_mul]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

theorem macDerivative_coeff (P : ℂ[X]) (i k : ℕ) :
    (macDerivative k P).coeff i = ((i+k).choose k : ℂ) * P.coeff (i+k) := by
  simpa [macDerivative, coeff_C_mul, div_eq_inv_mul] using
    surviving_coefficient P i k

@[simp] theorem macDerivative_roots (P : ℂ[X]) (k : ℕ) :
    (macDerivative k P).roots = (derivative^[k] P).roots := by
  apply roots_C_mul
  exact inv_ne_zero (by exact_mod_cast k.factorial_ne_zero)

theorem macDerivative_natDegree (P : ℂ[X]) (k : ℕ) :
    (macDerivative k P).natDegree = P.natDegree - k := by
  rw [macDerivative, natDegree_C_mul (inv_ne_zero (by exact_mod_cast k.factorial_ne_zero))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', natDegree_derivative, ih]
    omega

/-- Terminal fraction of Theorem 1 for arbitrary deterministic input arrays. -/
theorem derivative_terminal (P : ℕ → ℂ[X]) (k : ℕ → ℕ)
    (hP : ∀ N, (P N).natDegree = N) (hk : ∀ N, k N ≤ N)
    (ht : Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 1)) :
    Tendsto (fun N => zeroMeasure N (macDerivative (k N) (P N))) atTop (𝓝 0) := by
  apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
  rw [← NNReal.tendsto_coe]
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht
  simp only [sub_self] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [zeroMeasure_mass, macDerivative_natDegree, hP, NNReal.coe_div, NNReal.coe_natCast]
  rw [Nat.cast_sub (hk N), sub_div, div_self (by exact_mod_cast hN.ne')]

end ZeroEvolution
