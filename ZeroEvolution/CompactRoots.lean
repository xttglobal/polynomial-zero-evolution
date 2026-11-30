/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleHeatFinite
import ZeroEvolution.HeatPowers
import Mathlib.Analysis.Complex.Polynomial.GaussLucas

noncomputable section
open MeasureTheory Metric Polynomial Real Set
open scoped Multiset
namespace ZeroEvolution

private def factors (s : Multiset ℂ) : ℂ[X] := (s.map (X - C ·)).prod

private theorem heat_eval_factors_cons (N : ℕ) (τ z a : ℂ) (s : Multiset ℂ) (hn : s.card < N) :
    (heat N τ (factors (a ::ₘ s))).eval z =
      (z-a)*(heat N τ (factors s)).eval z + (τ/N)*
      (s.map fun x => (heat N τ (factors (s.erase x))).eval z).sum := by
  classical
  let H : ℂ[X] →+ ℂ := {
    toFun := fun P => (heat N τ P).eval z
    map_zero' := by simp [heat]
    map_add' := fun P Q => by simp [heat_add] }
  have hd : (factors s).derivative = (s.map fun x => factors (s.erase x)).sum := by
    simp [factors,derivative_prod,derivative_X_sub_C]
  have hs : factors (a ::ₘ s) = factors s * X - C a * factors s := by
    simp only [factors,Multiset.map_cons,Multiset.prod_cons]; ring
  have hm : (heat N τ (s.map fun x => factors (s.erase x)).sum).eval z =
      (s.map fun x => (heat N τ (factors (s.erase x))).eval z).sum := by
    change H _ = _
    rw [map_multiset_sum,Multiset.map_map]
    rfl
  rw [hs,heat_sub,heat_mul_X τ (by simpa [factors,natDegree_multiset_prod_X_sub_C_eq_card] using hn),
    heat_C_mul,heat_derivative,hd,eval_sub,eval_add,eval_mul,eval_mul,eval_mul,eval_C,eval_C,eval_X,hm]
  ring

/-- A disk containing the input roots expands by at most twice the square
root of the complex time. The proof deletes one root at a time and bounds
the ratios of the evolved products. -/
theorem heat_roots_disk {N : ℕ} {P : ℂ[X]} (hd : P.natDegree ≤ N) (τ : ℂ) {R : ℝ}
    (hr : ∀ a ∈ P.roots, ‖a‖ ≤ R) {z : ℂ} (hz : z ∈ (heat N τ P).roots) :
    ‖z‖ ≤ R+2*sqrt ‖τ‖ := by
  classical
  by_cases hτ : τ = 0
  · subst τ; simpa using hr z (by simpa using hz)
  have hP : P ≠ 0 := by rintro rfl; simpa [heat] using hz
  by_contra! hout
  let k := sqrt ‖τ‖
  have hk : 0 < k := sqrt_pos.mpr (norm_pos_iff.mpr hτ)
  have hk₂ : k^2 = ‖τ‖ := sq_sqrt (norm_nonneg τ)
  let F (s : Multiset ℂ) := (heat N τ (factors s)).eval z
  have hmain (s : Multiset ℂ) : s.card ≤ N → (∀ a ∈ s, ‖a‖ ≤ R) →
      F s ≠ 0 ∧ ∀ a ∈ s, k*‖F (s.erase a)‖ < ‖F s‖ := by
    induction s using Multiset.strongInductionOn with
    | _ s ih =>
      intro hcard hroot
      have hstep (a : ℂ) (ha : a ∈ s) : k*‖F (s.erase a)‖ < ‖F s‖ := by
        let t := s.erase a
        have ht : t.card < s.card := Multiset.card_erase_lt_of_mem ha
        have htN : t.card < N := ht.trans_le hcard
        have hN : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le t.card).trans_lt htN
        obtain ⟨hne,hl⟩ := ih t (Multiset.erase_lt.mpr ha) htN.le
          (fun x hx => hroot x (Multiset.erase_subset a s hx))
        have e : F s = (z-a)*F t + τ/N*(t.map fun x => F (t.erase x)).sum := by
          simpa only [Multiset.cons_erase ha,t,F] using heat_eval_factors_cons N τ z a t htN
        let A := (t.map fun x => F (t.erase x)).sum
        have hA : ‖A‖ ≤ (t.card:ℝ)*(‖F t‖/k) := by
          apply (norm_multiset_sum_le _).trans
          have H := Multiset.sum_le_card_nsmul ((t.map fun x => F (t.erase x)).map norm)
            (‖F t‖/k) (by
              intro u hu
              obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hu
              obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hv
              exact (le_div_iff₀ hk).mpr (by simpa [mul_comm] using (hl x hx).le))
          simpa only [Multiset.card_map,nsmul_eq_mul] using H
        have hAn : ‖τ/(N:ℂ)*A‖ ≤ k*‖F t‖ := by
          rw [norm_mul,norm_div,Complex.norm_natCast]
          calc
            _ ≤ (‖τ‖/N)*((N:ℝ)*(‖F t‖/k)) := by
              apply mul_le_mul_of_nonneg_left (hA.trans ?_) (by positivity)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast htN.le) (by positivity)
            _ = k*‖F t‖ := by rw [← hk₂]; field_simp <;> ring
        have hdist : 2*k < ‖z-a‖ := by
          linarith only [norm_sub_norm_le z a,hroot a ha,hout]
        have hlarge := mul_lt_mul_of_pos_right hdist (norm_pos_iff.mpr hne)
        have htri := norm_sub_le (F s) (τ/N*A)
        rw [show F s-τ/N*A = (z-a)*F t by rw [e]; abel, norm_mul] at htri
        linarith
      refine ⟨?_,hstep⟩
      rcases s.empty_or_exists_mem with h|⟨a,ha⟩
      · subst s
        simp [F,factors,heat_of_natDegree_le_one N τ 1 (by simp)]
      · exact norm_pos_iff.mp ((mul_nonneg hk.le (norm_nonneg _)).trans_lt (hstep a ha))
  have hp := (hmain P.roots (by simpa only [IsAlgClosed.card_roots_eq_natDegree] using hd) hr).1
  have hv := isRoot_of_mem_roots hz
  change (heat N τ P).eval z = 0 at hv
  conv_lhs at hv => rw [(IsAlgClosed.splits P).eq_prod_roots,heat_C_mul,eval_mul,eval_C]
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hP) hp) hv

end ZeroEvolution

