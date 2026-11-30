/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactRepresentative
import ZeroEvolution.ContactSaturation

noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

private theorem dyadic_mean_limit (μ : FiniteMeasure ℂ) (w : ℂ) :
    Tendsto (fun n : ℕ => (regularizedPotential μ ((1/2:ℝ)^n) w : EReal))
    atTop (𝓝 (canonicalPotential μ w)) := by
  apply tendsto_atTop_iInf
  intro n k h
  apply EReal.coe_le_coe_iff.mpr
  apply regularizedPotential_mono μ (by positivity) _ (pow_le_one₀ (by norm_num) (by norm_num))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem regularized_add (μ ν : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) (h₁ : r ≤ 1) :
    regularizedPotential (μ+ν) r w = regularizedPotential μ r w + regularizedPotential ν r w := by
  have hi (η : FiniteMeasure ℂ) : Integrable (truncatedLogKernel r w) (η : Measure ℂ) :=
    (integrable_const _).mono'
      (((continuous_truncatedLogKernel hr).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel hr h₁ le_rfl))
  simp only [regularizedPotential, FiniteMeasure.toMeasure_add, integral_add_measure (hi μ) (hi ν)]

theorem canonicalPotential_add (μ ν : FiniteMeasure ℂ) (w : ℂ) :
    canonicalPotential (μ+ν) w = canonicalPotential μ w + canonicalPotential ν w := by
  apply tendsto_nhds_unique (dyadic_mean_limit (μ+ν) w)
  have h := (EReal.continuousAt_add (Or.inl (canonicalPotential_ne_top μ w))
    (Or.inr (canonicalPotential_ne_top ν w))).tendsto.comp
    ((dyadic_mean_limit μ w).prodMk_nhds (dyadic_mean_limit ν w))
  apply h.congr
  intro n
  change (_ : EReal) + _ = (regularizedPotential (μ+ν) ((1/2:ℝ)^n) w : EReal)
  rw [regularized_add μ ν w (show 0 < (1/2:ℝ)^n by positivity) (pow_le_one₀ (by norm_num) (by norm_num)),
    EReal.coe_add]

private theorem le_of_ae_of_lsc_usc {w : ℂ} {H F : ℂ → EReal}
    (hH : LowerSemicontinuousAt H w) (hF : UpperSemicontinuousAt F w)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), H z ≤ F z) : H w ≤ F w := by
  by_contra! he
  obtain ⟨b,hb,hb'⟩ := exists_between he
  have hn := (hH b hb').and (hF b hb)
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp (Measure.dense_of_ae h w) _ hn
  exact (hz.2.trans hz.1).not_ge hz'

/-- If the minimum of two potentials agrees a.e. with a continuous function
near a point, the equality holds there for their upper representatives.
The sum is itself a potential, which controls the minimum at possible jumps. -/
theorem canonical_minimum_at {μ ν : FiniteMeasure ℂ} {H : ℂ → ℝ} (w : ℂ)
    (hH : ContinuousAt H w)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), min (normalizedPotential μ z) (normalizedPotential ν z) = H z) :
    min (canonicalPotential μ w) (canonicalPotential ν w) = (H w : EReal) := by
  let U := canonicalPotential μ
  let V := canonicalPotential ν
  let G := fun z => (H z : EReal)
  have hc : ContinuousAt G w := continuous_coe_real_ereal.continuousAt.comp hH
  have hm : ∀ᵐ z ∂(volume : Measure ℂ), G z ≤ U z ∧ G z ≤ V z := by
    filter_upwards [h, canonicalPotential_ae μ, canonicalPotential_ae ν] with z hz hu hv
    dsimp [G,U,V]
    rw [hu,hv, ← hz]
    exact ⟨EReal.coe_le_coe (min_le_left ..), EReal.coe_le_coe (min_le_right ..)⟩
  have h₁ := le_of_ae_of_lsc_usc hc.lowerSemicontinuousAt (canonicalPotential_upperSemicontinuous μ w) (hm.mono fun _ e => e.1)
  have h₂ := le_of_ae_of_lsc_usc hc.lowerSemicontinuousAt (canonicalPotential_upperSemicontinuous ν w) (hm.mono fun _ e => e.2)
  have hmax : UpperSemicontinuousAt (fun z => max (U z) (V z)) w :=
    UpperSemicontinuousAt.sup (canonicalPotential_upperSemicontinuous μ w) (canonicalPotential_upperSemicontinuous ν w)
  have hmax' : max (U w) (V w) ≠ ⊤ := ne_of_lt (max_lt (lt_top_iff_ne_top.mpr (canonicalPotential_ne_top μ w))
    (lt_top_iff_ne_top.mpr (canonicalPotential_ne_top ν w)))
  have hs : canonicalPotential (μ+ν) w ≤ max (U w) (V w) + G w := by
    apply canonicalPotential_le_of_uscAt_majorant w (hmax.add' hc.upperSemicontinuousAt
      (EReal.continuousAt_add (Or.inl hmax') (Or.inr (EReal.coe_ne_top _))))
    filter_upwards [h, canonicalPotential_ae μ, canonicalPotential_ae ν, canonicalPotential_ae (μ+ν)] with z hz hu hv huv
    rw [canonicalPotential_add, hu, hv] at huv
    dsimp [U,V,G]
    rw [hu, hv, ← huv, ← hz]
    rcases le_total (normalizedPotential μ z) (normalizedPotential ν z) with he|he
    · simp [max_eq_right (EReal.coe_le_coe he), min_eq_left he, add_comm]
    · simp [max_eq_left (EReal.coe_le_coe he), min_eq_right he]
  rw [canonicalPotential_add] at hs
  have hu : U w ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe (H w)).trans_le h₁)
  have hv : V w ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe (H w)).trans_le h₂)
  have e₁ := (EReal.coe_toReal (canonicalPotential_ne_top μ w) hu).symm
  have e₂ := (EReal.coe_toReal (canonicalPotential_ne_top ν w) hv).symm
  change U w + V w ≤ _ at hs
  change min (U w) (V w) = G w
  change U w = _ at e₁
  change V w = _ at e₂
  rw [e₁, e₂] at hs ⊢
  apply le_antisymm _ (le_min (e₁ ▸ h₁) (e₂ ▸ h₂))
  rcases le_total (U w).toReal (V w).toReal with ht | ht
  · rw [min_eq_left (EReal.coe_le_coe ht)]
    rw [max_eq_right (EReal.coe_le_coe ht), add_comm] at hs
    exact EReal.addLECancellable_coe _ hs
  · rw [min_eq_right (EReal.coe_le_coe ht)]
    rw [max_eq_left (EReal.coe_le_coe ht)] at hs
    exact EReal.addLECancellable_coe _ hs

private theorem coe_maximum (a b : ℝ) : max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (EReal.coe_le_coe h)]
  · rw [max_eq_left h,max_eq_left (EReal.coe_le_coe h)]

private theorem coe_minimum (a b : ℝ) : min (a : EReal) (b : EReal) = ((min a b : ℝ) : EReal) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (EReal.coe_le_coe h)]
  · rw [min_eq_right h,min_eq_right (EReal.coe_le_coe h)]

/-- The continuous representative of a minimum is recovered pointwise when
the two normalized log potentials have independent additive constants. -/
theorem canonical_shifted_minimum_at {μ ν : FiniteMeasure ℂ} {a b : ℝ} {H : ℂ → ℝ} (w : ℂ)
    (hH : ContinuousAt H w) (h : ∀ᵐ z ∂(volume : Measure ℂ),
      min (normalizedPotential μ z+a) (normalizedPotential ν z+b) = H z) :
    min (canonicalPotential μ w+(a:EReal)) (canonicalPotential ν w+(b:EReal)) = (H w : EReal) := by
  let U := fun z => canonicalPotential μ z+(a:EReal)
  let V := fun z => canonicalPotential ν z+(b:EReal)
  have hshift (σ : FiniteMeasure ℂ) (d : ℝ) : UpperSemicontinuousAt (fun z => canonicalPotential σ z+(d:EReal)) w :=
    UpperSemicontinuousAt.add' (canonicalPotential_upperSemicontinuous σ w) upperSemicontinuousAt_const
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
  have hlow : ∀ᵐ z ∂(volume : Measure ℂ), ((H z : ℝ) : EReal) ≤ U z ∧ ((H z : ℝ) : EReal) ≤ V z := by
    filter_upwards [h,canonicalPotential_ae μ,canonicalPotential_ae ν] with z hz hu hv
    simp only [U,V,hu,hv,← EReal.coe_add,EReal.coe_le_coe_iff,← hz]
    exact ⟨min_le_left ..,min_le_right ..⟩
  have hc := continuous_coe_real_ereal.continuousAt.comp hH
  have h₁ := le_of_ae_of_lsc_usc hc.lowerSemicontinuousAt (hshift μ a) (hlow.mono fun _ hz => hz.1)
  have h₂ := le_of_ae_of_lsc_usc hc.lowerSemicontinuousAt (hshift ν b) (hlow.mono fun _ hz => hz.2)
  have hμ : canonicalPotential μ w ≠ ⊥ := by
    intro he
    change (H w:EReal) ≤ canonicalPotential μ w+(a:EReal) at h₁
    simpa [he] using h₁
  have hν : canonicalPotential ν w ≠ ⊥ := by
    intro he
    change (H w:EReal) ≤ canonicalPotential ν w+(b:EReal) at h₂
    simpa [he] using h₂
  have eμ := (EReal.coe_toReal (canonicalPotential_ne_top μ w) hμ).symm
  have eν := (EReal.coe_toReal (canonicalPotential_ne_top ν w) hν).symm
  have hv : max (U w) (V w) ≠ ⊤ := by
    change max (canonicalPotential μ w+_) (canonicalPotential ν w+_) ≠ _
    rw [eμ,eν,← EReal.coe_add,← EReal.coe_add,coe_maximum]
    exact EReal.coe_ne_top _
  have hs : canonicalPotential (μ+ν) w ≤ max (U w) (V w)+((H w-a-b:ℝ):EReal) := by
    have hH' := continuous_coe_real_ereal.continuousAt.comp ((hH.sub_const a).sub_const b)
    apply canonicalPotential_le_of_uscAt_majorant w
      ((UpperSemicontinuousAt.sup (hshift μ a) (hshift ν b)).add' hH'.upperSemicontinuousAt
        (EReal.continuousAt_add (Or.inl hv) (Or.inr (EReal.coe_ne_top _))))
    filter_upwards [h,canonicalPotential_ae μ,canonicalPotential_ae ν,canonicalPotential_ae (μ+ν)]
      with z hz hu hv hsum
    rw [canonicalPotential_add,hu,hv,← EReal.coe_add,EReal.coe_eq_coe_iff] at hsum
    simp only [Function.comp_apply,U,V,hu,hv,← EReal.coe_add,coe_maximum,EReal.coe_le_coe_iff,← hsum,← hz]
    rcases le_total (normalizedPotential μ z+a) (normalizedPotential ν z+b) with he|he
    · rw [max_eq_right he,min_eq_left he]; linarith
    · rw [max_eq_left he,min_eq_right he]; linarith
  rw [canonicalPotential_add] at hs
  change canonicalPotential μ w+canonicalPotential ν w ≤ max (canonicalPotential μ w+_) (canonicalPotential ν w+_)+_ at hs
  rw [eμ,eν,← EReal.coe_add,← EReal.coe_add,← EReal.coe_add,coe_maximum,← EReal.coe_add,EReal.coe_le_coe_iff] at hs
  change (H w:EReal) ≤ canonicalPotential μ w+_ at h₁
  change (H w:EReal) ≤ canonicalPotential ν w+_ at h₂
  rw [eμ,← EReal.coe_add,EReal.coe_le_coe_iff] at h₁
  rw [eν,← EReal.coe_add,EReal.coe_le_coe_iff] at h₂
  rw [eμ,eν,← EReal.coe_add,← EReal.coe_add,coe_minimum,EReal.coe_eq_coe_iff]
  rcases le_total ((canonicalPotential μ w).toReal+a) ((canonicalPotential ν w).toReal+b) with he|he
  · rw [max_eq_right he] at hs
    rw [min_eq_left he]; linarith
  · rw [max_eq_left he] at hs
    rw [min_eq_right he]; linarith

end ZeroEvolution
