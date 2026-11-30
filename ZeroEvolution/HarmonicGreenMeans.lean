/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HarmonicAreaTests
import ZeroEvolution.DyadicMeanBounds

noncomputable section
open Filter Set Metric MeasureTheory Real
open scoped Topology
namespace ZeroEvolution

def harmonicGreenPotential (ω : ProbabilityMeasure ℂ) (a z : ℂ) :=
  normalizedPotential ω.toFiniteMeasure z + (∫ b, log (max 1 ‖b‖) ∂(ω:Measure ℂ)) - log ‖z-a‖

theorem measurable_harmonicGreenPotential (ω : ProbabilityMeasure ℂ) (a : ℂ) :
    Measurable (harmonicGreenPotential ω a) :=
  ((measurable_normalizedPotential _).add_const _).sub (Real.measurable_log.comp (measurable_id.sub measurable_const).norm)

private theorem fin {Ω : Set ℂ} {a z : ℂ} {ω : ProbabilityMeasure ℂ} (hω : IsHarmonicMeasure Ω a ω)
    (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω) (hz : z ≠ a) : canonicalPotential ω.toFiniteMeasure z ≠ ⊥ :=
  ne_of_gt ((EReal.bot_lt_coe _).trans_le (hω.log_pole_le_canonical hb ha hz))

theorem IsHarmonicMeasure.green_eq {Ω : Set ℂ} {a z : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω) (hz : z ≠ a) :
    harmonicGreenPotential ω a z = ordinaryLogPotential ω.toFiniteMeasure z - log ‖z-a‖ := by
  obtain ⟨R,hR⟩ := hω.compact_support hb
  rw [ordinaryLogPotential_of_finite _ hR (fin hω hb ha hz)]
  rfl

theorem IsHarmonicMeasure.green_nonneg {Ω : Set ℂ} {a z : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω) (hz : z ≠ a) :
    0 ≤ harmonicGreenPotential ω a z := by
  rw [hω.green_eq hb ha hz,sub_nonneg,norm_sub_rev z]
  exact hω.log_pole_le_potential hb ha hz

theorem IsHarmonicMeasure.green_bounded_on {Ω : Set ℂ} {a x : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω) {R : ℝ}
    (hx : R < dist x a) : ∃ B : ℝ, ∀ z ∈ closedBall x R, ‖harmonicGreenPotential ω a z‖ ≤ B := by
  let μ := ω.toFiniteMeasure
  let A := ∫ b, log (max 1 ‖b‖) ∂(ω:Measure ℂ)
  have hn (z : ℂ) (hz : z ∈ closedBall x R) : z ≠ a :=
    fun e => hx.not_ge (by simpa [e,mem_closedBall,dist_comm] using hz)
  have hc : ContinuousOn (fun z => regularizedPotential μ 1 z+A-log ‖z-a‖) (closedBall x R) :=
    ((regularizedPotential_continuous μ zero_lt_one le_rfl).add continuous_const).continuousOn.sub
      ((continuous_id.sub continuous_const).norm.continuousOn.log
        (fun z hz => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn z hz))))
  obtain ⟨B,hB⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hc
  refine ⟨B,fun z hz => ?_⟩
  rw [Real.norm_of_nonneg (hω.green_nonneg hb ha (hn z hz))]
  have hu := iInf_le (fun n : ℕ => (regularizedPotential μ ((1/2:ℝ)^n) z:EReal)) 0
  change canonicalPotential μ z ≤ _ at hu
  rw [(finite_potential_value μ z (fin hω hb ha (hn z hz))).2,EReal.coe_le_coe_iff,pow_zero] at hu
  apply (sub_le_sub_right (add_le_add_left hu A) (log ‖z-a‖)).trans
  exact (le_abs_self _).trans (hB z hz)

/-- Centered circle means consist of the truncated source potential and
a constant as long as the disk misses the pole. -/
theorem green_circleMean {a x : ℂ} (ω : ProbabilityMeasure ℂ) {r : ℝ} (hr : 0 < r) (hxa : r ≤ dist x a) :
    circleAverage (harmonicGreenPotential ω a) x r =
    regularizedPotential ω.toFiniteMeasure r x + (∫ b, log (max 1 ‖b‖) ∂(ω:Measure ℂ)) - log ‖x-a‖ := by
  let μ := ω.toFiniteMeasure
  let A := ∫ b, log (max 1 ‖b‖) ∂(ω:Measure ℂ)
  obtain ⟨hi,he⟩ := circleAverage_normalizedPotential μ x hr
  have hl : circleAverage (fun z : ℂ => log ‖z-a‖) x r = log ‖x-a‖ := by
    rw [dist_eq_norm] at hxa
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
      Real.posLog_eq_log_max_one (by positivity),← log_mul hr.ne' (by positivity),mul_max_of_nonneg _ _ hr.le]
    simp [hr.ne',← mul_assoc,max_eq_right hxa]
  change circleAverage (fun z => (normalizedPotential μ z+A)-log ‖z-a‖) x r = _
  have hiA : CircleIntegrable (fun z => normalizedPotential μ z+A) x r := hi.add (circleIntegrable_const _ _ _)
  rw [circleAverage_fun_sub hiA (circleIntegrable_log_norm_sub_const (a := a) r),
    circleAverage_fun_add hi (circleIntegrable_const _ _ _),circleAverage_const,he,hl]
  unfold regularizedPotential
  congr 2
  exact integral_congr_ae (.of_forall fun b => log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne')

theorem IsHarmonicMeasure.green_submean {Ω : Set ℂ} {a x : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω) {r : ℝ}
    (hr : 0 < r) (hxa : r ≤ dist x a) :
    harmonicGreenPotential ω a x ≤ circleAverage (harmonicGreenPotential ω a) x r := by
  have hx : x ≠ a := dist_pos.mp (hr.trans_le hxa)
  have h := canonicalPotential_le_mean ω.toFiniteMeasure x hr
  rw [(finite_potential_value _ _ (fin hω hb ha hx)).2,EReal.coe_le_coe_iff] at h
  rw [green_circleMean ω hr hxa]
  apply sub_le_sub_right (add_le_add_left (h.trans_eq ?_) _) _
  apply integral_congr_ae
  exact .of_forall fun _ => log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne'

theorem green_circleMean_mono {a x : ℂ} (ω : ProbabilityMeasure ℂ) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1) (hx : s ≤ dist x a) :
    circleAverage (harmonicGreenPotential ω a) x r ≤ circleAverage (harmonicGreenPotential ω a) x s := by
  rw [green_circleMean ω hr (hrs.trans hx),green_circleMean ω (hr.trans_le hrs) hx]
  exact sub_le_sub_right (add_le_add_left (regularizedPotential_mono _ hr hrs hs _) _) _

theorem IsHarmonicMeasure.green_dyadic_growth {Ω : Set ℂ} {a x : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω) (hx : x ≠ a)
    (he : harmonicGreenPotential ω a x = 0) {D : ℝ} (hD : 0 < D)
    (hd : Tendsto (fun j => diskMass ω.toFiniteMeasure x j/(dyadicRadius j)^2) atTop (𝓝 D)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j in atTop,
      c*(dyadicRadius j)^2 ≤ circleAverage (harmonicGreenPotential ω a) x (dyadicRadius j) ∧
        circleAverage (harmonicGreenPotential ω a) x (dyadicRadius j) ≤ C*(dyadicRadius j)^2 := by
  let μ := ω.toFiniteMeasure
  have hsmall := (tendsto_nhdsWithin_iff.mp dyadicRadius_tendsto).1.eventually_lt_const (dist_pos.mpr hx)
  have hv := (finite_potential_value μ x (fin hω hb ha hx)).2
  have hanti : Antitone (fun j => (regularizedPotential μ (dyadicRadius j) x:EReal)) := fun i j hij =>
    EReal.coe_le_coe (regularizedPotential_mono _ (dyadicRadius_pos _) (dyadicRadius_antitone hij)
      (pow_le_one₀ (by norm_num) (by norm_num)) _)
  have H : Tendsto (fun j => (regularizedPotential μ (dyadicRadius j) x:EReal)) atTop (𝓝 (canonicalPotential μ x)) :=
    tendsto_atTop_iInf hanti
  rw [hv] at H
  have ht := (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp H
  simp only [Function.comp_def,EReal.toReal_coe] at ht
  apply dyadic_means_of_positive_density _ _ hD hd
  · rw [← he]
    apply ((ht.add_const _).sub_const _).congr'
    exact hsmall.mono fun j hj => (green_circleMean ω (dyadicRadius_pos j) hj.le).symm
  · filter_upwards [hsmall] with j hj
    have hsj := dyadicRadius_antitone (Nat.le_succ j)
    rw [green_circleMean ω (dyadicRadius_pos j) hj.le,green_circleMean ω (dyadicRadius_pos (j+1)) (hsj.trans hj.le)]
    have hh := regularizedPotential_dyadic_layer μ x j
    constructor <;> linarith [hh.1,hh.2]

end ZeroEvolution
