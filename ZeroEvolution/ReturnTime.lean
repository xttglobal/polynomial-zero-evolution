/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
noncomputable section
open Real Set
namespace ZeroEvolution

def returnEquation (h : ℝ) := Real.log h - 1 + 1/(2*h)

theorem returnEquation_strictMono : StrictMonoOn returnEquation (Ici 1) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt returnEquation (1/x - 1/(2*x^2)) x := by
    unfold returnEquation
    have h := ((Real.hasDerivAt_log hx.ne').sub_const 1).add
      ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).const_mul 2) (by positivity))
    apply h.congr_deriv
    dsimp
    field_simp
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · exact fun x hx => (hd x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have hx0 := zero_lt_one.trans hx
    rw [(hd x hx0).deriv, sub_pos]
    apply one_div_lt_one_div_of_lt hx0
    nlinarith [sq_nonneg (x-1)]

/-- The positive return root above one exists and is unique. -/
theorem circle_return_time :
    ∃! y : ℝ, 1 < y ∧ returnEquation y = 0 := by
  have he : 1 < exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hleft : returnEquation 1 < 0 := by norm_num [returnEquation]
  have hright : 0 < returnEquation (exp 1) := by simp [returnEquation]; positivity
  obtain ⟨y, hy, heq⟩ := intermediate_value_Icc he.le returnEquation_strictMono_cont
    (show 0 ∈ Icc (returnEquation 1) (returnEquation (exp 1)) from ⟨hleft.le, hright.le⟩)
  refine ⟨y, ⟨lt_of_le_of_ne hy.1 (by rintro rfl; linarith), heq⟩, ?_⟩
  rintro z ⟨hz, hez⟩
  exact returnEquation_strictMono.injOn hz.le hy.1 (hez.trans heq.symm)
where
  returnEquation_strictMono_cont : ContinuousOn returnEquation (Icc 1 (exp 1)) := by
    unfold returnEquation
    exact ((Real.continuousOn_log.mono (fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))).sub
      continuousOn_const).add (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun x hx => mul_ne_zero two_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))))

/-- The scalar return precedes the disappearance of the plateau. -/
theorem circle_return_lt_exp {y : ℝ} (hy : 1 < y) (he : returnEquation y = 0) : y < exp 1 := by
  have hx : 1 < exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hr : 0 < returnEquation (exp 1) := by simp [returnEquation]; positivity
  by_contra! h
  have hle := returnEquation_strictMono.monotoneOn hx.le hy.le h
  linarith

theorem circle_plateau_criterion {h : ℝ} (hh : 0 < h) :
    0 ≤ (log h - 1)/2 ↔ exp 1 ≤ h := by
  rw [← Real.le_log_iff_exp_le hh]
  constructor <;> intro h <;> linarith

end ZeroEvolution
