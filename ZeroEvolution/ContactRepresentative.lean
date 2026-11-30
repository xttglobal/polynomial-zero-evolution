/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactOrder
import ZeroEvolution.CanonicalPotential
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
open Filter MeasureTheory Metric Real Set
open scoped Topology ENNReal
namespace ZeroEvolution

/-- Every positive-radius Jensen mean is an upper bound for the canonical
representative at the disk center. -/
theorem canonicalPotential_le_mean (μ : FiniteMeasure ℂ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    canonicalPotential μ z ≤ ((∫ a, meanKernel z r a ∂μ) : ℝ) := by
  have hδ : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := (hδ.eventually_lt_const hr).exists
  let d := (1/2:ℝ)^n
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : canonicalPotential μ z ≤ (regularizedPotential μ d z : EReal) :=
    iInf_le (fun j : ℕ => (regularizedPotential μ ((1/2:ℝ)^j) z : EReal)) n
  apply hp.trans
  apply EReal.coe_le_coe_iff.mpr
  have hEq : regularizedPotential μ d z = ∫ a, meanKernel z d a ∂μ := by
    unfold regularizedPotential meanKernel truncatedLogKernel
    congr 1
    funext a
    rw [Real.log_div (lt_max_of_lt_left hd).ne' (lt_max_of_lt_left zero_lt_one).ne']
  rw [hEq]
  apply integral_mono (integrable_meanKernel μ z hd) (integrable_meanKernel μ z hr)
  intro a
  apply log_le_log (div_pos (lt_max_of_lt_left hd) (lt_max_of_lt_left zero_lt_one))
  exact div_le_div_of_nonneg_right (max_le_max_right _ hn.le) (lt_max_of_lt_left zero_lt_one).le

private theorem mean_le_of_ae_ball {μ : FiniteMeasure ℂ} {w : ℂ} {r R c : ℝ}
    (hr : 0 < r) (hR : r < R)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball w R → normalizedPotential μ z ≤ c) :
    (∫ a, meanKernel w r a ∂μ) ≤ c := by
  let D := ball w (R-r)
  have hm : MeasurableSet {z : ℂ | z ∈ ball w R → normalizedPotential μ z ≤ c} := by
    convert! (measurableSet_ball (x := w) (ε := R)).compl.union
      (measurableSet_le (measurable_normalizedPotential μ) (measurable_const (a := c))) using 1
    ext z
    simp [imp_iff_not_or]
  have he := ae_circles_of_ae hm h r
  let A := {x : ℂ | (∫ a, meanKernel x r a ∂μ) ≤ c}
  have hclosed : IsClosed (Dᶜ ∪ A) := isOpen_ball.isClosed_compl.union
    (isClosed_le (continuous_mean_potential μ hr) continuous_const)
  have hall : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ Dᶜ ∪ A := by
    filter_upwards [he] with x hx
    by_cases hD : x ∈ D
    · right
      change (∫ a, meanKernel x r a ∂μ) ≤ c
      rw [← (circleAverage_normalizedPotential μ x hr).2, circleAverage, smul_eq_mul,
        intervalIntegral.integral_of_le two_pi_pos.le]
      have hpt : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)), normalizedPotential μ (circleMap x r t) ≤ c := by
        filter_upwards [hx] with t ht
        apply ht
        change dist (circleMap x r t) w < R
        have hd : dist (circleMap x r t) x = r := circleMap_mem_sphere x hr.le t
        change dist x w < R-r at hD
        linarith [dist_triangle (circleMap x r t) x w]
      have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
        (circleAverage_normalizedPotential μ x hr).1
      have hc := integral_mono_ae hI (integrable_const c) hpt
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le
        two_pi_pos.le, sub_zero] at hc
      calc _ ≤ (2*π)⁻¹ * (2*π*c) := mul_le_mul_of_nonneg_left hc (by positivity)
           _ = _ := inv_mul_cancel_left₀ two_pi_pos.ne' _
    · exact Or.inl hD
  have hw := Measure.dense_of_ae hall w
  change w ∈ closure (Dᶜ ∪ A) at hw
  rw [hclosed.closure_eq] at hw
  exact hw.resolve_left (not_not.mpr (mem_ball_self (sub_pos.mpr hR)))

/-- The upper representative is the least upper semicontinuous a.e. majorant
of the normalized potential. This extends comparison across planar null sets. -/
theorem canonicalPotential_le_of_uscAt_majorant {μ : FiniteMeasure ℂ} {F : ℂ → EReal}
    (w : ℂ) (hF : UpperSemicontinuousAt F w)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), (normalizedPotential μ z : EReal) ≤ F z) :
    canonicalPotential μ w ≤ F w := by
  by_contra! hlt
  obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (hF c hc)
  have hlocal : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball w R → normalizedPotential μ z ≤ c :=
    h.mono fun z hz hD => EReal.coe_le_coe_iff.mp (hz.trans (hball hD).le)
  exact hc'.not_ge ((canonicalPotential_le_mean μ w (half_pos hR)).trans
    (EReal.coe_le_coe_iff.mpr (mean_le_of_ae_ball (half_pos hR) (half_lt_self hR) hlocal)))

theorem canonicalPotential_le_of_usc_majorant {μ : FiniteMeasure ℂ} {F : ℂ → EReal}
    (hF : UpperSemicontinuous F)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), (normalizedPotential μ z : EReal) ≤ F z) (w : ℂ) :
    canonicalPotential μ w ≤ F w :=
  canonicalPotential_le_of_uscAt_majorant w (hF w) h

/-- A planar a.e. comparison with the maximum of two potential representatives
therefore holds at every point. -/
theorem canonicalPotential_le_max_of_ae {μ ν η : FiniteMeasure ℂ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ),
      normalizedPotential μ z ≤ max (normalizedPotential ν z) (normalizedPotential η z))
    (w : ℂ) : canonicalPotential μ w ≤ max (canonicalPotential ν w) (canonicalPotential η w) := by
  apply canonicalPotential_le_of_usc_majorant ((canonicalPotential_upperSemicontinuous ν).sup
    (canonicalPotential_upperSemicontinuous η)) _ w
  filter_upwards [h, canonicalPotential_ae ν, canonicalPotential_ae η] with z hz he hf
  rw [he, hf, le_max_iff]
  rw [le_max_iff] at hz
  exact hz.imp EReal.coe_le_coe_iff.mpr EReal.coe_le_coe_iff.mpr

/-- A planar a.e. order without additive shift extends to the canonical
representatives at every center, including singularities. -/
theorem canonicalPotential_le_of_ae {μ ν : FiniteMeasure ℂ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), normalizedPotential μ z ≤ normalizedPotential ν z)
    (w : ℂ) : canonicalPotential μ w ≤ canonicalPotential ν w := by
  apply canonicalPotential_le_of_usc_majorant (canonicalPotential_upperSemicontinuous ν) _ w
  filter_upwards [h, canonicalPotential_ae ν] with z hz he
  exact he ▸ EReal.coe_le_coe_iff.mpr hz

/-- On each individual circle of positive radius the canonical representative
agrees arc-almost-everywhere with the integral. -/
theorem canonicalPotential_circle_ae (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)), canonicalPotential μ (circleMap w r t) =
      (normalizedPotential μ (circleMap w r t) : EReal) := by
  let ang := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  have hnull : ∀ᵐ t ∂ang, ∀ᵐ a ∂(μ : Measure ℂ), a ≠ circleMap w r t := by
    apply (Measure.ae_ae_comm (p := fun (a : ℂ) (t : ℝ) => a ≠ circleMap w r t)
      (measurableSet_eq_fun measurable_fst ((continuous_circleMap _ _).measurable.comp measurable_snd)).compl).mp
    apply ae_of_all
    intro a
    have ha := ((Set.countable_singleton a).preimage_circleMap w hr.ne').ae_notMem ang
    simpa [Set.mem_preimage, eq_comm] using ha
  filter_upwards [hnull, (circle_logKernel_integrable μ w hr).prod_right_ae] with t h₁ h₂
  exact canonicalPotential_of_integrable μ (circleMap w r t) h₁ h₂

/-- The canonical extended-real potential satisfies the submean inequality on
every circle. Its trace is finite arc-almost-everywhere and integrable. -/
theorem canonicalPotential_submean (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    CircleIntegrable (fun z => (canonicalPotential μ z).toReal) w r ∧
    canonicalPotential μ w ≤ (circleAverage (fun z => (canonicalPotential μ z).toReal) w r : ℝ) := by
  have he : (fun t => (canonicalPotential μ (circleMap w r t)).toReal)
      =ᵐ[volume.restrict (Ioc 0 (2*π))] fun t => normalizedPotential μ (circleMap w r t) :=
    (canonicalPotential_circle_ae μ w hr).mono fun t ht => by
      simpa only [EReal.toReal_coe] using congrArg EReal.toReal ht
  obtain ⟨hi,hj⟩ := circleAverage_normalizedPotential μ w hr
  rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le] at hi ⊢
  refine ⟨hi.congr he.symm, ?_⟩
  apply (canonicalPotential_le_mean μ w hr).trans_eq
  rw [← hj]
  congr 1
  unfold circleAverage
  rw [intervalIntegral.integral_of_le two_pi_pos.le, intervalIntegral.integral_of_le two_pi_pos.le]
  exact congrArg _ (integral_congr_ae he.symm)

end ZeroEvolution
