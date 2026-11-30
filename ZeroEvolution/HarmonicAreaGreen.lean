/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactBalayage
import ZeroEvolution.ContactHarmonicLog
import ZeroEvolution.ContactJensen
import ZeroEvolution.CompactLogFarField

noncomputable section
open Filter Set Metric MeasureTheory Real
open scoped Topology BoundedContinuousFunction ENNReal
namespace ZeroEvolution

theorem IsHarmonicMeasure.integral_eq_of_local_means {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω)
    {u : ℂ → ℝ} (hc : Continuous u) (hmean : ∀ c : ℂ, ∀ r : ℝ, 0 < r →
      closedBall c r ⊆ Ω → circleAverage u c r = u c) : ∫ x, u x ∂(ω:Measure ℂ) = u a := by
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  let T := |M|
  have hT : 0 ≤ T := abs_nonneg _
  let f : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-T) (min T (u x)))
    (continuous_const.max (continuous_const.min hc)) T (fun x => by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩)
  have eq (x : ℂ) (hx : x ∈ closure Ω) : f x = u x := by
    have H : |u x| ≤ T := (hM x hx).trans (le_abs_self M)
    change max (-T) (min T (u x)) = u x
    rw [min_eq_right (abs_le.mp H).2,max_eq_right (abs_le.mp H).1]
  have H := hω.integral_eq_of_circleMean f fun c r hr h => by
    rw [circleAverage_congr_sphere (f₂ := u) (fun z hz => eq z
      (subset_closure (h (sphere_subset_closedBall (by simpa [abs_of_pos hr] using hz))))),
      hmean c r hr h,eq c (subset_closure (h (mem_closedBall_self hr.le)))]
  have hs : ∀ᵐ x ∂(ω:Measure ℂ), x ∈ frontier Ω := hω.supported
  rw [← eq a (subset_closure ha),← H]
  exact integral_congr_ae (hs.mono fun x hx => (eq x (frontier_subset_closure hx)).symm)

theorem IsHarmonicMeasure.compact_support {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hb : Bornology.IsBounded Ω) :
    ∃ R : ℝ, ∀ᵐ b ∂(ω:Measure ℂ), ‖b‖ ≤ R := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb.closure
  have h : ∀ᵐ b ∂(ω:Measure ℂ), b ∈ frontier Ω := hω.supported
  exact ⟨R,h.mono fun b hb => hR b (frontier_subset_closure hb)⟩

/-- The compactly supported harmonic measure has a nonnegative Green
potential difference at every point except its source pole. -/
theorem IsHarmonicMeasure.log_pole_le_canonical {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω)
    {z : ℂ} (hz : z ≠ a) :
    ((log ‖a-z‖-(∫ b, log (max 1 ‖b‖) ∂(ω:Measure ℂ)):ℝ):EReal) ≤ canonicalPotential ω.toFiniteMeasure z := by
  let μ := ω.toFiniteMeasure
  obtain ⟨R,hR⟩ := hω.compact_support hb
  let A := ∫ b, log (max 1 ‖b‖) ∂(μ:Measure ℂ)
  have hA := compact_log_offset_integrable μ hR
  have H : ((log ‖a-z‖-A:ℝ):EReal) ≤ canonicalPotential μ z := by
    apply le_iInf
    intro j
    let r := dyadicRadius j
    have hr := dyadicRadius_pos j
    let u (b : ℂ) := log (max r ‖b-z‖)
    have hc : Continuous u := (continuous_const.max (continuous_id.sub continuous_const).norm).log
      (fun _ => (lt_max_of_lt_left hr).ne')
    have h := hω.truncated_log_ge hb z hr
    have hbase : log ‖a-z‖ ≤ u a := log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)) (le_max_right ..)
    have hS : ∀ᵐ b ∂(μ:Measure ℂ), b ∈ closedBall (0:ℂ) R := by simpa [μ,mem_closedBall] using hR
    have hi : Integrable u (μ:Measure ℂ) := by
      simpa only [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hS] using
        hc.continuousOn.integrableOn_compact (μ := (μ:Measure ℂ)) (isCompact_closedBall 0 R)
    apply EReal.coe_le_coe_iff.mpr
    change _ ≤ ∫ b, log (max r ‖z-b‖)-log (max 1 ‖b‖) ∂(μ:Measure ℂ)
    simp_rw [norm_sub_rev z]
    rw [integral_sub hi hA]
    exact sub_le_sub_right (hbase.trans h) A
  exact H

theorem IsHarmonicMeasure.log_pole_le_potential {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω)
    {z : ℂ} (hz : z ≠ a) : log ‖a-z‖ ≤ ordinaryLogPotential ω.toFiniteMeasure z := by
  obtain ⟨R,hR⟩ := hω.compact_support hb
  have H := hω.log_pole_le_canonical hb ha hz
  have hfin := ne_of_gt ((EReal.bot_lt_coe _).trans_le H)
  rw [(finite_potential_value ω.toFiniteMeasure z hfin).2,EReal.coe_le_coe_iff] at H
  rw [ordinaryLogPotential_of_finite ω.toFiniteMeasure hR hfin]
  exact (sub_le_iff_le_add.mp H)

end ZeroEvolution

