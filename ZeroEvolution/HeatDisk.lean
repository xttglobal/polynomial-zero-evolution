/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Heat
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
open Polynomial Finset Metric
namespace ZeroEvolution

theorem eval_iterated_derivative (P : ℂ[X]) (k : ℕ) :
    (fun z => (derivative^[k] P).eval z) = iteratedDeriv k (fun z => P.eval z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ← ih, Function.iterate_succ_apply']
    exact funext fun z => ((derivative^[k] P).hasDerivAt z).deriv.symm

private theorem factorial_bound {j N : ℕ} (hj : 2*j ≤ N) :
    ((2*j).factorial : ℝ) ≤ (j.factorial : ℝ) * (N : ℝ)^j := by
  have he := Nat.factorial_mul_descFactorial (by omega : j ≤ 2*j)
  rw [show 2*j-j=j by omega] at he
  exact_mod_cast (he ▸ Nat.mul_le_mul_left j.factorial
    ((Nat.descFactorial_le_pow (2*j) j).trans (Nat.pow_le_pow_left hj _)) :
    (2*j).factorial ≤ j.factorial * N^j)

/-- The disk inequality of §2, in the pointwise version on the Cauchy circle
centered at the output evaluation point. The radius and time are independent of N. -/
theorem heat_disk_bound {N : ℕ} (hN : 0 < N) (τ w : ℂ) (P : ℂ[X])
    {b M : ℝ} (hb : 0 < b) (hτ : ‖τ‖ ≤ b^2) (hM : 0 ≤ M)
    (hP : ∀ z ∈ sphere w b, ‖P.eval z‖ ≤ M) :
    ‖(heat N τ P).eval w‖ ≤ 2*M := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hterm (j : ℕ) (hj : j ∈ range (N/2+1)) :
      ‖(C ((τ / (2*N))^j / (j.factorial : ℂ)) * derivative^[2*j] P).eval w‖ ≤
        (1/(2:ℝ))^j * M := by
    have hjn : 2*j ≤ N := by rw [mem_range] at hj; omega
    have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (2*j) hb P.differentiable.diffContOnCl hP
    rw [← eval_iterated_derivative] at he
    simp only [eval_mul, eval_C, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_ofNat]
    calc
      _ ≤ (b^2 / (2*N))^j / (j.factorial : ℝ) *
          (((j.factorial : ℝ)*N^j)*M / b^(2*j)) := by
            gcongr
            exact he.trans (by gcongr; exact factorial_bound hjn)
      _ = _ := by
        rw [div_pow, mul_pow, ← pow_mul]
        rw [one_div, inv_pow]
        field_simp
  rw [heat, eval_finsetSum]
  exact (norm_sum_le ..).trans ((sum_le_sum hterm).trans (by
    rw [← sum_mul]
    gcongr
    exact sum_geometric_two_le _))

end ZeroEvolution
