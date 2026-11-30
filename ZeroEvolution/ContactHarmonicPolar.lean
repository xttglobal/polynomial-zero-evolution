/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HarmonicMeasure
import ZeroEvolution.ContactPolarEnergy

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology BoundedContinuousFunction

namespace ZeroEvolution

/-- At each point outside a bounded domain its harmonic measure has finite
logarithmic potential. The bound is uniform in the truncation radius, including
when the evaluation point lies on an irregular part of the boundary. -/
theorem IsHarmonicMeasure.finite_potential {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hΩ : Bornology.IsBounded Ω) {b : ℂ} (hb : b ∉ Ω) :
    canonicalPotential ω.toFiniteMeasure b ≠ ⊥ := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).mp hΩ
  let A := max 1 R + ‖b‖
  have hA (z : ℂ) (hz : z ∈ Ω) : max 1 ‖z‖ ≤ A := by
    have h := hR hz
    rw [mem_closedBall, dist_zero_right] at h
    exact (max_le_max_left 1 h).trans (le_add_of_nonneg_right (norm_nonneg b))
  have hd (z : ℂ) (hz : z ∈ Ω) : ‖z-b‖ ≤ A := by
    have h := hR hz
    rw [mem_closedBall, dist_zero_right] at h
    exact (norm_sub_le z b).trans (add_le_add_left (h.trans (le_max_right ..)) _)
  have hl : ((log ‖a-b‖-log A:ℝ):EReal) ≤ canonicalPotential ω.toFiniteMeasure b := by
    apply le_iInf
    intro n
    let r := dyadicRadius n
    have hr : 0 < r := dyadicRadius_pos n
    have hr' : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let f : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => -truncatedLogKernel r b z)
      (((continuous_truncatedLogKernel hr).comp (continuous_const.prodMk continuous_id)).neg)
      (log ((1+‖b‖)/r)) (fun z => by
        rw [norm_neg]; exact norm_truncatedLogKernel hr hr' le_rfl z)
    have hf (z : ℂ) (hz : z ∈ Ω) : f z ≤ log A - log ‖z-b‖ := by
      change -(log (max r ‖b-z‖)-log (max 1 ‖z‖)) ≤ _
      rw [norm_sub_rev b z]
      have hx := Real.log_le_log (lt_max_of_lt_left zero_lt_one) (hA z hz)
      have hy := Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hb)))
        (le_max_right r ‖z-b‖)
      linarith
    have htest := hω.integral_le (perronMajorant_log_of_le hb hd hf)
    change (∫ z, -truncatedLogKernel r b z ∂(ω : Measure ℂ)) ≤ _ at htest
    rw [integral_neg] at htest
    apply EReal.coe_le_coe_iff.mpr
    change _ ≤ ∫ z, truncatedLogKernel r b z ∂(ω : Measure ℂ)
    linarith
  exact ne_of_gt ((EReal.bot_lt_coe _).trans_le hl)

/-- Harmonic measure of a bounded open set annihilates every logarithmically
polar set, including uncountable and nonmeasurable subsets of a pole locus. -/
theorem IsHarmonicMeasure.polar_null {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {s : Set ℂ} (σ : FiniteMeasure ℂ) (hp : ∀ z ∈ s, canonicalPotential σ z = ⊥) :
    (ω : Measure ℂ) s = 0 := by
  have hs : ∀ᵐ z ∂(ω : Measure ℂ), z ∈ frontier Ω := hω.supported
  have h := ae_infinite_self_potential_on_pole_set ω.toFiniteMeasure σ
  change ∀ᵐ z ∂(ω : Measure ℂ), _ at h
  rw [← compl_compl s, ← mem_ae_iff]
  filter_upwards [h,hs] with z hz he
  intro H
  have hnot : z ∉ Ω := fun h => Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) he h
  exact hω.finite_potential hb hnot (hz (hp z H))

end ZeroEvolution
