/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Heat
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
open Polynomial Finset
namespace ZeroEvolution

private abbrev boundedPolys (N : ℕ) := degreeLE ℂ (N : WithBot ℕ)

private def diff (N : ℕ) : Module.End ℂ (boundedPolys N) :=
  (derivative (R := ℂ)).restrict fun p hp => mem_degreeLE.mpr (degree_le_of_natDegree_le
    ((natDegree_derivative_le p).trans ((Nat.sub_le ..).trans
      (natDegree_le_of_degree_le (mem_degreeLE.mp hp)))))

private theorem diff_pow (N j : ℕ) (p : boundedPolys N) :
    (((diff N ^ j) p : boundedPolys N) : ℂ[X]) = derivative^[j] (p : ℂ[X]) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
    exact congrArg derivative ih

private def generator (N : ℕ) (τ : ℂ) : Module.End ℂ (boundedPolys N) :=
  (τ/(2*N)) • (diff N ^ 2)

private theorem generator_pow (N j : ℕ) (τ : ℂ) (p : boundedPolys N) :
    (((generator N τ ^ j) p : boundedPolys N) : ℂ[X]) =
      (τ / (2*N)) ^ j • derivative^[2*j] (p : ℂ[X]) := by
  simp only [generator, smul_pow, ← pow_mul, LinearMap.smul_apply, SetLike.val_smul, diff_pow]

private theorem generator_nil (N : ℕ) (τ : ℂ) :
    generator N τ ^ (N / 2 + 1) = 0 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [generator_pow, iterate_derivative_eq_zero, smul_zero]
  · rfl
  · have h := natDegree_le_of_degree_le (mem_degreeLE.mp p.property)
    omega

private theorem exponential_heat (N : ℕ) (τ : ℂ) (p : boundedPolys N) :
    ((IsNilpotent.exp (generator N τ) p : boundedPolys N) : ℂ[X]) = heat N τ p := by
  rw [IsNilpotent.exp_eq_sum (generator_nil N τ), heat, LinearMap.sum_apply, Submodule.coe_sum]
  apply sum_congr rfl
  intro j hj
  rw [LinearMap.smul_apply]
  change (j.factorial : ℚ)⁻¹ • (((generator N τ ^ j) p : boundedPolys N) : ℂ[X]) = _
  rw [generator_pow, ← smul_eq_C_mul]
  have hscalar : ((j.factorial : ℚ)⁻¹ : ℂ) * (τ / (2*N)) ^ j =
      (τ / (2*N)) ^ j / (j.factorial : ℂ) := by push_cast; ring
  rw [← hscalar, mul_smul]
  simpa using ratCast_smul_eq ℚ ℂ ((j.factorial : ℚ)⁻¹) ((τ / (2*N))^j • derivative^[2*j] (p : ℂ[X]))

/-- Exact finite exponential inverse, before any limit is taken. -/
theorem heat_inverse {N : ℕ} (τ : ℂ) {P : ℂ[X]} (h : P.natDegree ≤ N) :
    heat N (-τ) (heat N τ P) = P := by
  let p : boundedPolys N := ⟨P, mem_degreeLE.mpr (degree_le_of_natDegree_le h)⟩
  have he := IsNilpotent.exp_neg_mul_exp_self (a := generator N τ) ⟨_, generator_nil N τ⟩
  have hneg : generator N (-τ) = - generator N τ := by
    unfold generator
    rw [neg_div]
    exact neg_smul (τ/(2*N)) ((diff N)^2)
  rw [← hneg] at he
  have hp := congrArg (fun T : Module.End ℂ (boundedPolys N) => ((T p : boundedPolys N) : ℂ[X])) he
  simpa only [Module.End.mul_apply, exponential_heat, Module.End.one_apply] using hp

end ZeroEvolution
