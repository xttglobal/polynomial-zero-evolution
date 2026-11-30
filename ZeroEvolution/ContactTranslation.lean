/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactRepresentative

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology
namespace ZeroEvolution

/-- Translation of the source in the normalized logarithmic potential. -/
def translatedMeasure (μ : FiniteMeasure ℂ) (w : ℂ) := μ.map (fun b => b+w)

private def offsetKernel (w b : ℂ) := log (max 1 ‖b‖)-log (max 1 ‖b+w‖)

private theorem weight_add (a b : ℂ) : max 1 ‖a+b‖ ≤ (max 1 ‖a‖)*(1+‖b‖) := by
  have h := le_max_left 1 ‖a‖
  have he := le_max_right 1 ‖a‖
  apply max_le
  · nlinarith [mul_nonneg (le_trans zero_le_one h) (norm_nonneg b)]
  · apply (norm_add_le a b).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (norm_nonneg b)]

private theorem norm_offsetKernel (w b : ℂ) : ‖offsetKernel w b‖ ≤ log (1+‖w‖) := by
  have h := log_le_log (lt_max_of_lt_left zero_lt_one) (weight_add b w)
  have h' := log_le_log (lt_max_of_lt_left zero_lt_one) (weight_add (b+w) (-w))
  have p : 0 < 1+‖w‖ := by positivity
  simp only [add_neg_cancel_right, norm_neg] at h'
  rw [log_mul (lt_max_of_lt_left zero_lt_one).ne' p.ne'] at h h'
  rw [Real.norm_eq_abs,abs_le,offsetKernel]
  constructor <;> linarith

private theorem integral_offsetKernel (μ : FiniteMeasure ℂ) (w : ℂ) :
    Integrable (offsetKernel w) (μ : Measure ℂ) := by
  apply (integrable_const _).mono' _ (ae_of_all _ (norm_offsetKernel w))
  unfold offsetKernel; fun_prop

/-- Translating the polynomial coordinate and its roots together changes
the normalized potential by a scalar even for unbounded source supports.
The equality holds pointwise, including at all poles of the potential. -/
theorem canonicalPotential_translated (μ : FiniteMeasure ℂ) (w : ℂ) :
    ∃ c : ℝ, ∀ z, canonicalPotential (translatedMeasure μ w) (z+w) = canonicalPotential μ z+(c:EReal) := by
  let c := ∫ b, offsetKernel w b ∂μ
  refine ⟨c,fun z => ?_⟩
  let r (n : ℕ) := (1/2:ℝ)^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hd (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hi (n : ℕ) : Integrable (truncatedLogKernel (r n) z) (μ : Measure ℂ) :=
    (integrable_const _).mono'
      (((continuous_truncatedLogKernel (hr n)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel (hr n) (hd n) le_rfl))
  have he (n : ℕ) : regularizedPotential (translatedMeasure μ w) (r n) (z+w) = regularizedPotential μ (r n) z+c := by
    rw [regularizedPotential,translatedMeasure,FiniteMeasure.toMeasure_map,
      integral_map (f := truncatedLogKernel (r n) (z+w)) (by fun_prop : AEMeasurable (fun b : ℂ => b+w) (μ : Measure ℂ))
        (((continuous_truncatedLogKernel (hr n)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)]
    change (∫ b, truncatedLogKernel (r n) (z+w) (b+w) ∂μ) = _
    rw [show (fun b => truncatedLogKernel (r n) (z+w) (b+w)) =
        fun b => truncatedLogKernel (r n) z b+offsetKernel w b by
      funext b; rw [truncatedLogKernel, truncatedLogKernel, offsetKernel, show z+w-(b+w)=z-b by abel]; ring,
      integral_add (hi n) (integral_offsetKernel μ w)]
    rfl
  have hlim (σ : FiniteMeasure ℂ) (y : ℂ) : Tendsto (fun n => (regularizedPotential σ (r n) y : EReal))
      atTop (𝓝 (canonicalPotential σ y)) := by
    apply tendsto_atTop_iInf
    intro n k h
    apply EReal.coe_le_coe_iff.mpr
    apply regularizedPotential_mono σ (hr k) _ (hd n)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  apply tendsto_nhds_unique (hlim _ _)
  have h := (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c)) (Or.inr (EReal.coe_ne_top c))).tendsto.comp
    ((hlim μ z).prodMk_nhds (tendsto_const_nhds (x := (c:EReal))))
  exact h.congr fun n => (EReal.coe_add ..).symm.trans (congrArg (fun x : ℝ => (x:EReal)) (he n).symm)

end ZeroEvolution
