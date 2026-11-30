/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferRadialLower
import ZeroEvolution.CircleMeans

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology
namespace ZeroEvolution

/-- Translation changes a large circular Jensen mean by at most log 2 times
the total mass once the circle radius exceeds the displacement. -/
theorem centeredRadialMean_origin_le {μ : FiniteMeasure ℂ} (w : ℂ) {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≤ r) :
    centeredRadialMean μ 0 r ≤ centeredRadialMean μ w r+(μ.mass:ℝ)*log 2 := by
  have hpoint (b : ℂ) : meanKernel 0 r b ≤ meanKernel w r b+log 2 := by
    let B := max r ‖w-b‖
    have hB : 0 < B := lt_max_of_lt_left hr
    have hbn : ‖b‖ ≤ ‖w‖+‖w-b‖ := by simpa using norm_sub_le w (w-b)
    have hx : max r ‖b‖ ≤ B*2 := max_le (by linarith [show r ≤ B from le_max_left ..])
      (by linarith [show r ≤ B from le_max_left ..,show ‖w-b‖ ≤ B from le_max_right ..])
    have hlog := log_le_log (lt_max_of_lt_left hr) hx
    rw [log_mul hB.ne' (by norm_num)] at hlog
    simp only [meanKernel,zero_sub,norm_neg,log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne']
    change log (max r ‖b‖)-_ ≤ log B-_+log 2
    linarith
  have h := integral_mono (integrable_meanKernel μ 0 hr)
    ((integrable_meanKernel μ w hr).add (integrable_const _)) hpoint
  simpa only [centeredRadialMean,Pi.add_apply,integral_add (integrable_meanKernel μ w hr) (integrable_const _),
    integral_const,smul_eq_mul,FiniteMeasure.measureReal_eq_coe_coeFn,FiniteMeasure.mass] using h

/-- A positive mass surplus over the Taylor cut forces arbitrarily distant
circles on which the input height lies entirely above any prescribed level. -/
theorem canonicalPotential_good_superlog_circles (μ : FiniteMeasure ℂ) (w : ℂ) {t : ℝ}
    (ht : t < (μ.mass:ℝ)) (A R₀ : ℝ) :
    ∃ R : ℝ, R₀ ≤ R ∧ 0 < R ∧ ∀ z : ℂ, ‖z-w‖ = R → ((A+t*log R : ℝ):EReal) < canonicalPotential μ z := by
  let s := (t+(μ.mass:ℝ))/2
  have hs : t < s := by dsimp [s]; linarith
  have hs' : s < (μ.mass:ℝ) := by dsimp [s]; linarith
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((circle_mean_mass μ).eventually_const_lt hs')
  have hlarge : Tendsto (fun r : ℝ => (s-t)*log r) atTop atTop := tendsto_log_atTop.const_mul_atTop (sub_pos.mpr hs)
  obtain ⟨D,hD⟩ := eventually_atTop.mp (hlarge.eventually_gt_atTop (A+1+(μ.mass:ℝ)*log 2))
  obtain ⟨R,hR,hr,hcirc⟩ := canonicalPotential_good_radii μ w zero_lt_one (max (max (max ‖w‖ R₀) B) (max D 2))
  have h₀ : max ‖w‖ R₀ ≤ R := (le_max_left ..).trans ((le_max_left ..).trans hR)
  have h₁ : B ≤ R := (le_max_right ..).trans ((le_max_left ..).trans hR)
  have h₂ : max D 2 ≤ R := (le_max_right ..).trans hR
  have hlog : 0 < log R := log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) ((le_max_right ..).trans h₂))
  have hmean := (lt_div_iff₀ hlog).mp (hB R h₁)
  have htrans := centeredRadialMean_origin_le (μ := μ) w hr ((le_max_left ..).trans h₀)
  change s*log R < centeredRadialMean μ 0 R at hmean
  have hdiff := hD R ((le_max_left ..).trans h₂)
  refine ⟨R,(le_max_right ..).trans h₀,hr,fun z hz => lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) (hcirc z hz)⟩
  nlinarith only [hmean,htrans,hdiff]

/-- The degree bound on the low Taylor polynomial provides a uniform bound
on its logarithmic height after subtracting the target slope. -/
theorem canonicalPotential_exterior_log_bound (ν : FiniteMeasure ℂ) {t : ℝ} (hm : (ν.mass:ℝ) ≤ t)
    (z : ℂ) (hz : 1 ≤ ‖z‖) : canonicalPotential ν z ≤ (((ν.mass:ℝ)*log 2+t*log ‖z‖:ℝ):EReal) := by
  have h := iInf_le (fun n : ℕ => (regularizedPotential ν ((1/2:ℝ)^n) z : EReal)) 0
  simp only [pow_zero] at h
  change canonicalPotential ν z ≤ (regularizedPotential ν 1 z : EReal) at h
  apply h.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hi : Integrable (truncatedLogKernel 1 z) (ν : Measure ℂ) := by
    apply (integrable_const _).mono' (((continuous_truncatedLogKernel zero_lt_one).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact ae_of_all _ (norm_truncatedLogKernel (show (0:ℝ)<1 from zero_lt_one) le_rfl (le_refl ‖z‖))
  have hB (b : ℂ) : truncatedLogKernel 1 z b ≤ log (1+‖z‖) := by
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_truncatedLogKernel zero_lt_one le_rfl (le_refl ‖z‖) b)
  have hle := integral_mono hi (integrable_const (log (1+‖z‖))) hB
  simp only [integral_const,smul_eq_mul,FiniteMeasure.measureReal_eq_coe_coeFn] at hle
  change (∫ b, truncatedLogKernel 1 z b ∂ν) ≤ (ν.mass:ℝ)*log (1+‖z‖) at hle
  have he := log_le_log (by positivity : 0 < 1+‖z‖) (by linarith : 1+‖z‖ ≤ 2*‖z‖)
  rw [log_mul (by norm_num) (by linarith : ‖z‖ ≠ 0)] at he
  change (∫ b, truncatedLogKernel 1 z b ∂ν) ≤ _
  calc _ ≤ (ν.mass:ℝ)*log (1+‖z‖) := hle
       _ ≤ (ν.mass:ℝ)*(log 2+log ‖z‖) := mul_le_mul_of_nonneg_left he (show 0 ≤ (ν.mass:ℝ) from ν.mass.property)
       _ ≤ _ := by rw [mul_add]; exact add_le_add_right (mul_le_mul_of_nonneg_right hm (log_nonneg hz)) _

/-- The lower Taylor branch is at the contact level on a good outer circle.
This is enough to enclose the pole by a strict-level separator inside it. -/
theorem taylor_contact_outer_circle (μ : FiniteMeasure ℂ) (w : ℂ) {t C A : ℝ} (ht : t < (μ.mass:ℝ))
    (l g : ℂ → EReal) (hl : ∀ z : ℂ, 1 ≤ ‖z-w‖ → l z ≤ (A:EReal))
    (hmin : ∀ z ≠ w, min (l z) (g z) ≤ (C:EReal))
    (hphase : ∀ z ≠ w, canonicalPotential μ z-((t*log ‖z-w‖:ℝ):EReal) ≤ max (l z) (g z)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ sphere w R, l z ≤ (C:EReal) := by
  obtain ⟨R,hR,hr,hcirc⟩ := canonicalPotential_good_superlog_circles μ w ht A 1
  refine ⟨R,hr,fun z hz => ?_⟩
  have hnorm : ‖z-w‖ = R := by simpa only [mem_sphere,dist_eq_norm] using hz
  have hne : z ≠ w := fun h => hr.ne (by simpa [h] using hnorm)
  have hlarge := hcirc z hnorm
  have hlt : (A:EReal) < canonicalPotential μ z-((t*log ‖z-w‖:ℝ):EReal) := by
    rw [hnorm,EReal.lt_sub_iff_add_lt (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)),← EReal.coe_add]
    exact hlarge
  have hgap := (hl z (hnorm.symm ▸ hR)).trans_lt (hlt.trans_le (hphase z hne))
  have hlg : l z < g z := (lt_max_iff.mp hgap).resolve_left (lt_irrefl _)
  simpa only [min_eq_left hlg.le] using hmin z hne

end ZeroEvolution
