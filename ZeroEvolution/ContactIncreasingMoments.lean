/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactObstacleOrder
import ZeroEvolution.ContactObstacleRecurrence
import ZeroEvolution.ContactSweepData
import Mathlib.MeasureTheory.Measure.Sub

noncomputable section
open Classical MeasureTheory Filter Metric Set Real
open scoped Topology ENNReal BoundedContinuousFunction
namespace ZeroEvolution

theorem IsObstacleProbe.difference_test {K : Set ℂ} (hK : IsCompact K) {η ξ : FiniteMeasure ℂ}
    (hη : IsObstacleProbe K η) (hξ : IsObstacleProbe K ξ) :
    ∃ f : ℂ →ᵇ ℝ, (∀ z, f z = ordinaryLogPotential η z-ordinaryLogPotential ξ z) ∧
      ∀ c r, 0 < r → closedBall c r ⊆ Kᶜ → circleAverage (f:ℂ → ℝ) c r = f c := by
  obtain ⟨U,hu,he⟩ := hη.continuous_potential
  obtain ⟨V,hv,hf⟩ := hξ.continuous_potential
  obtain ⟨h₁,m₁⟩ := compact_charge_harmonic_test hK hη.supported hu he
  obtain ⟨h₂,m₂⟩ := compact_charge_harmonic_test hK hξ.supported hv hf
  let F z := ordinaryLogPotential η z-ordinaryLogPotential ξ z
  have hc : Continuous F := h₁.sub h₂
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let l := comap (norm : ℂ → ℝ) atTop
  have ha := compact_log_far_field η hη.mass (hη.supported.mono fun b hb => hB b hb) (l := l) (z := id) tendsto_comap
  have hb := compact_log_far_field ξ hξ.mass (hξ.supported.mono fun b hb => hB b hb) (l := l) (z := id) tendsto_comap
  have hfar : Tendsto F l (𝓝 0) := by simpa only [sub_sub_sub_cancel_right,id_eq,sub_zero] using ha.sub hb
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp (hfar.norm.eventually_lt_const (by simp : ‖(0:ℝ)‖ < 1)))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hc.continuousOn
  have hbounded (z : ℂ) : ‖F z‖ ≤ max C 1 := by
    by_cases hz : ‖z‖ ≤ R
    · exact (hC z (by simpa using hz)).trans (le_max_left ..)
    · exact (hR _ (le_of_not_ge hz) z rfl).le.trans (le_max_right ..)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup F hc _ hbounded,fun _ => rfl,fun c r hr hB => ?_⟩
  change circleAverage (ordinaryLogPotential η-ordinaryLogPotential ξ) c r = _
  rw [circleAverage_sub (h₁.continuousOn.circleIntegrable hr.le) (h₂.continuousOn.circleIntegrable hr.le),m₁ _ _ hr hB,m₂ _ _ hr hB]
  rfl

/-- Monotone finite measures with finite limiting mass converge against every
bounded continuous test. The error is the mass of the remaining positive
measure times the bound of the test. -/
theorem increasingMeasureLimit_integral {ν : ℕ → Measure ℂ} (hm : Monotone ν)
    [IsFiniteMeasure (increasingMeasureLimit ν hm)] (f : ℂ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂increasingMeasureLimit ν hm)) := by
  let τ := increasingMeasureLimit ν hm
  have hle (n : ℕ) : ν n ≤ τ := by
    apply Measure.le_iff.mpr
    intro A hA
    exact increasingMeasureLimit_apply hm hA ▸ le_iSup (fun n => ν n A) n
  letI (n : ℕ) : IsFiniteMeasure (ν n) := isFiniteMeasure_of_le τ (hle n)
  have hmass : Tendsto (fun n => ν n univ) atTop (𝓝 (τ univ)) := by
    rw [show τ univ = _ from increasingMeasureLimit_apply hm MeasurableSet.univ]
    exact tendsto_atTop_iSup (fun n m h => hm h univ)
  have hl := tendsto_const_nhds (x := τ.real univ) |>.sub ((ENNReal.continuousAt_toReal (measure_ne_top τ univ)).tendsto.comp hmass)
  have herr (n : ℕ) : ‖(∫ x, f x ∂ν n)-(∫ x, f x ∂τ)‖ ≤ ‖f‖*(τ.real univ-(ν n).real univ) := by
    have he := Measure.sub_add_cancel_of_le (hle n)
    have hi (μ : Measure ℂ) [IsFiniteMeasure μ] := f.integrable μ
    have he' : (τ-ν n).real univ = τ.real univ-(ν n).real univ := by
      simp [Measure.real,Measure.sub_apply MeasurableSet.univ (hle n),ENNReal.toReal_sub_of_le (hle n univ) (measure_ne_top _ _)]
    have hsplit := integral_add_measure (hi (τ-ν n)) (hi (ν n))
    rw [he] at hsplit
    rw [← he',hsplit,show (∫ x, f x ∂ν n)-((∫ x, f x ∂(τ-ν n))+(∫ x, f x ∂ν n)) = -(∫ x, f x ∂(τ-ν n)) by ring,norm_neg]
    exact norm_integral_le_of_norm_le_const (.of_forall fun x => f.norm_coe_le_norm x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) herr
  simpa only [Function.comp_apply,sub_self,mul_zero,Measure.real] using hl.const_mul ‖f‖

end ZeroEvolution
