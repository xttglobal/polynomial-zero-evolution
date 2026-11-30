/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactRepresentative

noncomputable section
open Filter MeasureTheory Metric Real Set
open scoped Topology
namespace ZeroEvolution

private abbrev angle := (volume : Measure ℝ).restrict (Ioc 0 (2*π))

private theorem angle_mass : angle.real univ = 2*π := by
  rw [angle, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le two_pi_pos.le, sub_zero]

private def mean (μ : FiniteMeasure ℂ) (w : ℂ) (r : ℝ) := ∫ a, meanKernel w r a ∂μ

private theorem integral_circle (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ θ, normalizedPotential μ (circleMap w r θ) ∂angle = 2*π*mean μ w r := by
  have h := (circleAverage_normalizedPotential μ w hr).2
  rw [circleAverage, intervalIntegral.integral_of_le two_pi_pos.le, smul_eq_mul] at h
  change (2*π)⁻¹ * _ = mean μ w r at h
  change ∫ θ, normalizedPotential μ (circleMap w r θ) ∂angle = _
  field_simp at h
  linarith

private theorem local_upper (μ : FiniteMeasure ℂ) (w : ℂ) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 w, canonicalPotential μ z ≤ B := by
  refine ⟨mean μ w 1 + 1, ?_⟩
  have hu := canonicalPotential_le_mean μ w zero_lt_one
  have ht : (mean μ w 1 : EReal) < ((mean μ w 1 + 1 : ℝ) : EReal) := by
    apply EReal.coe_lt_coe_iff.mpr; linarith
  exact ((canonicalPotential_upperSemicontinuous μ w) _ (hu.trans_lt ht)).mono fun _ h => h.le

/-- If the upper Taylor branch exceeds its common floor only where the input
potential is below the logarithmic threshold, its center value is the floor.
No finite-value assumption on the input potential at the nonatom is used. -/
theorem central_contact_value {μ η : FiniteMeasure ℂ} {w : ℂ} {C b t : ℝ}
    (hw : (μ : Measure ℂ) {w} = 0) (ht : 0 < t)
    (hlow : ∀ z ≠ w, (C : EReal) ≤ canonicalPotential η z)
    (hcontact : ∀ z ≠ w, (C : EReal) < canonicalPotential η z →
      canonicalPotential μ z ≤ canonicalPotential η z + ((b+t*log ‖z-w‖ : ℝ) : EReal)) :
    canonicalPotential η w = (C : EReal) := by
  obtain ⟨D,hD⟩ := local_upper η w
  obtain ⟨A,hA⟩ := local_upper μ w
  let B := max D C
  let S := max A (B+b)
  have hBC : 0 ≤ B-C := sub_nonneg.mpr (le_max_right ..)
  obtain ⟨R,hR₀,hR⟩ := Metric.mem_nhds_iff.mp (hD.and hA)
  have hmain : ∀ᶠ r : ℝ in 𝓝[>] 0,
      mean η w r ≤ C + ((B-C)/t)*(mean μ w r/log r - S/log r) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
      (eventually_lt_nhds hR₀).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hrR hr₁
    have hl := log_neg hr hr₁
    have hx : 0 < -(t*log r) := by nlinarith [mul_neg_of_pos_of_neg ht hl]
    let G := fun θ => normalizedPotential η (circleMap w r θ)
    let U := fun θ => normalizedPotential μ (circleMap w r θ)
    have hi (σ : FiniteMeasure ℂ) : Integrable (fun θ => normalizedPotential σ (circleMap w r θ)) angle :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp (circleAverage_normalizedPotential σ w hr).1
    have hp : ∀ᵐ θ ∂angle, (-(t*log r))*(G θ-C) ≤ (B-C)*(S-U θ) := by
      filter_upwards [canonicalPotential_circle_ae μ w hr, canonicalPotential_circle_ae η w hr] with θ hμ hη
      let z := circleMap w r θ
      have hz : dist z w = r := circleMap_mem_sphere w hr.le θ
      have hz' : z ≠ w := fun h => hr.ne' (by simpa [h] using hz.symm)
      obtain ⟨hG,hU⟩ := hR (show z ∈ ball w R from hz.trans_lt hrR)
      change canonicalPotential η z ≤ _ at hG
      change canonicalPotential μ z ≤ _ at hU
      change canonicalPotential η z = (G θ : EReal) at hη
      change canonicalPotential μ z = (U θ : EReal) at hμ
      rw [hη, EReal.coe_le_coe_iff] at hG
      rw [hμ, EReal.coe_le_coe_iff] at hU
      have hGB := hG.trans (le_max_left D C)
      by_cases he : G θ ≤ C
      · exact (mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr he)).trans
          (mul_nonneg hBC (sub_nonneg.mpr (hU.trans (le_max_left ..))))
      · have hC' : (C:EReal) < canonicalPotential η z := by rw [hη]; exact EReal.coe_lt_coe_iff.mpr (lt_of_not_ge he)
        have hu := hcontact z hz' hC'
        rw [hμ,hη, ← EReal.coe_add, EReal.coe_le_coe_iff, ← dist_eq_norm, hz] at hu
        have hd : -(t*log r) ≤ S-U θ := by linarith [le_max_right A (B+b)]
        calc _ ≤ (-(t*log r))*(B-C) := mul_le_mul_of_nonneg_left (by linarith) hx.le
             _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd hBC
    have he := integral_mono_ae (((hi η).sub (integrable_const C)).const_mul _)
      (((integrable_const S).sub (hi μ)).const_mul _) hp
    change (∫ θ, (-(t*log r))*(G θ-C) ∂angle) ≤ ∫ θ, (B-C)*(S-U θ) ∂angle at he
    rw [integral_const_mul, integral_const_mul, integral_sub (hi η) (integrable_const C),
      integral_sub (integrable_const S) (hi μ), integral_const, integral_const, smul_eq_mul, smul_eq_mul,
      angle_mass, show (∫ θ, G θ ∂angle) = _ from integral_circle η w hr,
      show (∫ θ, U θ ∂angle) = _ from integral_circle μ w hr] at he
    have he' : (-(t*log r))*(mean η w r-C) ≤ (B-C)*(S-mean μ w r) := by
      apply (mul_le_mul_iff_right₀ two_pi_pos).mp
      nlinarith only [he]
    have hd := (le_div_iff₀ hx).mpr (by simpa only [mul_comm (mean η w r-C)] using he' :
      (mean η w r-C)*(-(t*log r)) ≤ (B-C)*(S-mean μ w r))
    have heq : (B-C)*(S-mean μ w r)/(-(t*log r)) = (B-C)/t*(mean μ w r/log r - S/log r) := by
      field_simp; ring
    linarith [heq]
  have hlim := (circle_mean_nonatom hw).sub (tendsto_log_nhdsGT_zero.const_div_atBot S)
  have hlim' : Tendsto (fun r => C+((B-C)/t)*(mean μ w r/log r-S/log r)) (𝓝[>] 0) (𝓝 C) := by
    simpa [mean] using (hlim.const_mul ((B-C)/t)).const_add C
  apply le_antisymm
  · apply ge_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp hlim')
    filter_upwards [hmain,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with r he hr
    exact (canonicalPotential_le_mean η w hr).trans (EReal.coe_le_coe he)
  · by_contra! hc
    have hn := ((canonicalPotential_upperSemicontinuous η w) _ hc).filter_mono
      (nhdsWithin_le_nhds (s := {w}ᶜ))
    obtain ⟨z,hz,hne⟩ := (hn.and (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] w, z ≠ w)).exists
    exact hz.not_ge (hlow z hne)

end ZeroEvolution
