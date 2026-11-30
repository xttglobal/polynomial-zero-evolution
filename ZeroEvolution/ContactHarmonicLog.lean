/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HarmonicMeasure
import ZeroEvolution.ContactJensen

noncomputable section
open Filter Set Metric Real MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace ZeroEvolution

/-- The truncated logarithmic kernel satisfies the submean inequality on
every circle, including circles through the logarithmic pole. -/
theorem log_max_norm_sub_submean {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (c b : ℂ) :
    log (max δ ‖c-b‖) ≤ circleAverage (fun z : ℂ => log (max δ ‖z-b‖)) c r := by
  let F (z : ℂ) := log (max δ ‖z-b‖)
  have hF : Continuous F := (continuous_const.max (continuous_id.sub continuous_const).norm).log
    (fun _ => (lt_max_of_lt_left hδ).ne')
  have hFi : CircleIntegrable F c r := hF.continuousOn.circleIntegrable hr.le
  by_cases hb : ‖c-b‖ ≤ δ
  · rw [max_eq_left hb,← circleAverage_const (log δ) c r]
    exact circleAverage_mono (circleIntegrable_const _ _ _) hFi
      (fun z _ => log_le_log hδ (le_max_left ..))
  have hmean : circleAverage (fun z : ℂ => log ‖z-b‖) c r = log (max r ‖c-b‖) := by
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
      Real.posLog_eq_log_max_one (by positivity),← log_mul hr.ne' (by positivity),mul_max_of_nonneg _ _ hr.le]
    simp [hr.ne',← mul_assoc]
  rw [max_eq_right (le_of_not_ge hb)]
  apply (log_le_log (hδ.trans (lt_of_not_ge hb)) (le_max_right r ‖c-b‖)).trans
  rw [← hmean,circleAverage,circleAverage,smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr two_pi_pos.le)
  apply intervalIntegral.integral_mono_ae two_pi_pos.le (circleIntegrable_log_norm_sub_const r) hFi
  filter_upwards [((Set.countable_singleton b).preimage_circleMap c hr.ne').ae_notMem (volume : Measure ℝ)]
    with θ hθ
  apply log_le_log _ (le_max_right ..)
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using hθ))

/-- A harmonic measure dominates the truncated logarithmic potential of its
pole. The evaluation point may lie in the domain, on its boundary or outside.
The comparison constant is exact for every truncation radius. -/
theorem IsHarmonicMeasure.truncated_log_ge {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hb : Bornology.IsBounded Ω)
    (b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    log (max δ ‖a-b‖) ≤ ∫ z, log (max δ ‖z-b‖) ∂(ω : Measure ℂ) := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall b).mp hb.closure
  let D := max δ R
  have hD : 0 < D := lt_max_of_lt_left hδ
  let G (z : ℂ) := -log (max δ ‖z-b‖)
  have hG : Continuous G := ((continuous_const.max (continuous_id.sub continuous_const).norm).log
    (fun _ => (lt_max_of_lt_left hδ).ne')).neg
  let f : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => max (-log D) (G z)) (continuous_const.max hG) (|log D|+|log δ|) (fun z => by
      rw [Real.norm_eq_abs,abs_le]
      have h₁ : G z ≤ -log δ := neg_le_neg (log_le_log hδ (le_max_left ..))
      have h₂ := le_max_left (-log D) (G z)
      constructor
      · linarith [le_abs_self (log D),abs_nonneg (log δ)]
      · exact max_le (by linarith [neg_le_abs (log D),abs_nonneg (log δ)])
          (by linarith [abs_nonneg (log D),neg_le_abs (log δ)]))
  have hlog (z : ℂ) (hz : z ∈ closure Ω) : -log D ≤ G z := by
    have h₁ := hR hz
    rw [mem_closedBall,dist_eq_norm] at h₁
    exact neg_le_neg (log_le_log (lt_max_of_lt_left hδ) (max_le (le_max_left ..) (h₁.trans (le_max_right ..))))
  have he (z : ℂ) (hz : z ∈ closure Ω) : f z = G z := max_eq_right (hlog z hz)
  have hmaj : PerronMajorant Ω f G := by
    refine ⟨⟨-log D,fun z hz => hlog z (subset_closure hz)⟩,hG.continuousOn.lowerSemicontinuousOn,?_,?_⟩
    · intro c r hr _
      refine ⟨hG.continuousOn.circleIntegrable hr.le,?_⟩
      have h := log_max_norm_sub_submean hδ hr c b
      change circleAverage (fun z : ℂ => -log (max δ ‖z-b‖)) c r ≤ -log (max δ ‖c-b‖)
      simpa [circleAverage] using neg_le_neg h
    · intro x hx d hd
      rw [he x (frontier_subset_closure hx)] at hd
      exact (hG.continuousWithinAt.eventually (lt_mem_nhds hd)).mono fun _ hz => hz.le
  have hm := hω.integral_le hmaj
  have hs : ∀ᵐ z ∂(ω : Measure ℂ), z ∈ frontier Ω := hω.supported
  rw [integral_congr_ae (hs.mono fun z hz => he z (frontier_subset_closure hz))] at hm
  change (∫ z, -log (max δ ‖z-b‖) ∂(ω : Measure ℂ)) ≤ -log (max δ ‖a-b‖) at hm
  rw [integral_neg,neg_le_neg_iff] at hm
  exact hm

end ZeroEvolution
