/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactMinimum
import ZeroEvolution.HeatTransferNormalization

noncomputable section
open Filter MeasureTheory Set Real Complex
open scoped Topology NNReal
namespace ZeroEvolution

private theorem truncations_tendsto (μ : FiniteMeasure ℂ) (z : ℂ) :
    Tendsto (fun n : ℕ => (regularizedPotential μ ((1/2:ℝ)^n) z : EReal)) atTop (𝓝 (canonicalPotential μ z)) := by
  apply tendsto_atTop_iInf
  intro n m h
  apply EReal.coe_le_coe_iff.mpr
  apply regularizedPotential_mono μ (by positivity) _ (pow_le_one₀ (by norm_num) (by norm_num))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Positive rescaling commutes with the canonical representative, including
at its poles. -/
theorem canonicalPotential_smul_positive (μ : FiniteMeasure ℂ) (z : ℂ) {q : ℝ≥0} (hq : 0 < q) :
    canonicalPotential (q • μ) z = ((q:ℝ):EReal)*canonicalPotential μ z := by
  have hq' : ((q:ℝ):EReal) ≠ 0 := by exact_mod_cast hq.ne'
  apply tendsto_nhds_unique (truncations_tendsto (q • μ) z)
  have h := (EReal.continuousAt_mul (p := (((q:ℝ):EReal),canonicalPotential μ z)) (Or.inl hq')
    (Or.inl hq') (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (truncations_tendsto μ z))
  apply h.congr
  intro n
  change ((q:ℝ):EReal)*(regularizedPotential μ _ z : EReal) = (regularizedPotential (q • μ) _ z : EReal)
  rw [← EReal.coe_mul]
  simp [regularizedPotential,FiniteMeasure.toMeasure_smul,NNReal.smul_def,smul_eq_mul]

theorem canonicalPotential_point_value (A z : ℂ) : canonicalPotential (point A) z =
    if z=A then ⊥ else ((Real.log ‖z-A‖-Real.log (max 1 ‖A‖):ℝ):EReal) := by
  by_cases h : z=A
  · subst z
    rw [if_pos rfl]
    apply tendsto_nhds_unique (truncations_tendsto (point A) A)
    have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg
      (Real.log_neg (by norm_num : 0 < (1/2:ℝ)) (by norm_num))
    have h' := EReal.tendsto_coe_atBot.comp (tendsto_atBot_add_const_right _ (-Real.log (max 1 ‖A‖)) hn)
    apply h'.congr
    intro n
    simp [regularizedPotential,point,truncatedLogKernel,Real.log_pow,sub_eq_add_neg,le_of_lt (show 0 < (1/2:ℝ)^n by positivity)]
  · rw [if_neg h,canonicalPotential_of_integrable]
    · simp [normalizedPotential,point,Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr h)).ne'
        (lt_max_of_lt_left zero_lt_one).ne']
    · simpa [point] using Ne.symm h
    · exact integrable_dirac (by finiteness)

/-- Exact change of logarithmic phase, including the remote atom where the
canonical representative takes minus infinity. The scale is the original
input degree and the additive constant restores its original normalization. -/
theorem augmented_canonical_phase (μ : FiniteMeasure ℂ) (w z : ℂ) {q : ℝ≥0} (hq : 0 < q)
    {D : ℝ} (hD : 0 < D) (hp : z ≠ w+D/2) :
    canonicalPotential (μ+(2*q) • point (w+D)) z +
      ((2*(q:ℝ)*Real.log (max 1 ‖w+D‖) - q*Real.log ‖z-(w+D/2)‖ - q*Real.log 4 -
        q*Real.log ‖(w+D/2)-(w+D)‖:ℝ):EReal) =
      if z=w+D then ⊥ else canonicalPotential μ z + (((q:ℝ)*rationalKernel (-(z-w)/D):ℝ):EReal) := by
  rw [canonicalPotential_add,canonicalPotential_smul_positive _ _ (mul_pos (by norm_num) hq),canonicalPotential_point_value]
  by_cases ha : z=w+D
  · rw [if_pos ha,if_pos ha,EReal.mul_bot_of_pos (show (0:EReal) < (((2*q:ℝ≥0):ℝ):EReal) by exact_mod_cast (mul_pos (by norm_num : (0:ℝ≥0)<2) hq))]
    simp
  · rw [if_neg ha,if_neg ha,add_assoc,← EReal.coe_mul,← EReal.coe_add]
    congr 2
    push_cast
    rw [← augmented_log_normalization hD w z ha hp]
    ring

end ZeroEvolution
