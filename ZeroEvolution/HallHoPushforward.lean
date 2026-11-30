/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CauchyDivergence
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

noncomputable section
open MeasureTheory Set Complex Filter
open scoped Topology NNReal MeasureTheory Laplacian ContDiff
namespace ZeroEvolution

private def jac (τ : ℂ) (A : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ - (ContinuousLinearMap.mul ℝ ℂ τ).comp A

private theorem jac_apply (τ : ℂ) (A : ℂ →L[ℝ] ℂ) (v : ℂ) :
    jac τ A v = v - τ * A v := rfl

private theorem det_coords (D : ℂ →L[ℝ] ℂ) :
    D.det = (D 1).re * (D I).im - (D I).re * (D 1).im := by
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI D.toLinearMap, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem apply_components (B : ℂ →L[ℝ] ℂ) (x : ℂ) :
    B x = x.re • B 1 + x.im • B I := by
  rw [← B.map_smul, ← B.map_smul, ← B.map_add]
  congr 1
  simp [Complex.real_smul]

private theorem jac_density (A B : ℂ →L[ℝ] ℂ) (τ : ℂ) (h : ∀ v, A v = B (jac τ A v)) :
    (jac τ A).det * ((B 1).re - (B I).im) = (A 1).re - (A I).im := by
  let D := jac τ A
  have he (v : ℂ) : A v = (D v).re • B 1 + (D v).im • B I :=
    (h v).trans (apply_components ..)
  rw [det_coords]
  change ((D 1).re * (D I).im - (D I).re * (D 1).im) * _ = _
  calc _ = (A 1).re * (D I).im - (A I).re * (D 1).im +
          (A 1).im * (D I).re - (A I).im * (D 1).re := by
            have h₁ := congrArg Complex.re (he 1)
            have h₂ := congrArg Complex.re (he I)
            have h₃ := congrArg Complex.im (he 1)
            have h₄ := congrArg Complex.im (he I)
            simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
              Complex.smul_im, smul_eq_mul] at h₁ h₂ h₃ h₄
            linear_combination -(D I).im * h₁ + (D 1).im * h₂ - (D I).re * h₃ + (D 1).re * h₄
       _ = _ := by
         simp only [D, jac_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
           Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im]
         ring

private theorem jac_det_positive (τ : ℂ) (A : ℂ →L[ℝ] ℂ) (h : ‖τ‖ * ‖A‖ < 1) :
    0 < (jac τ A).det := by
  let d (s : ℝ) := (jac (s • τ) A).det
  have d0 : d 0 = 1 := by simp [d, det_coords, jac_apply]
  have dc : Continuous d := by
    simp only [d, det_coords, jac_apply]
    fun_prop
  have dn (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : d s ≠ 0 := by
    intro hz
    have hker := (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
    obtain ⟨v, hv, hn⟩ := ((jac (s • τ) A).toLinearMap.ker).ne_bot_iff.mp hker
    change jac (s • τ) A v = 0 at hv
    have eq := sub_eq_zero.mp ((jac_apply _ _ _).symm.trans hv)
    have value : ‖v‖ ≤ (s * ‖τ‖ * ‖A‖) * ‖v‖ := by
      calc ‖v‖ = ‖s • τ‖ * ‖A v‖ := by conv_lhs => rw [eq, norm_mul]
           _ ≤ ‖s • τ‖ * (‖A‖ * ‖v‖) :=
             mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)
           _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]; ring
    have lt : s * ‖τ‖ * ‖A‖ < 1 := by
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) hs.2).trans_lt h
    exact (not_lt_of_ge value) (by simpa using mul_lt_mul_of_pos_right lt (norm_pos_iff.mpr hn))
  by_contra! hd
  have hend : d 1 ≤ 0 := by simpa [d] using hd
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' zero_le_one dc.continuousOn
    (show (0:ℝ) ∈ Icc (d 1) (d 0) from ⟨hend, by rw [d0]; norm_num⟩)
  exact dn s hs hz

private theorem lip_image_null {F : ℂ → ℂ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {s : Set ℂ} (hs : volume s = 0) : volume (F '' s) = 0 := by
  let ν := (μH[Module.finrank ℝ ℂ] : Measure ℂ)
  have hμν := Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure ℂ) ν
  have hνμ := Measure.absolutelyContinuous_isAddHaarMeasure ν (volume : Measure ℂ)
  apply hμν
  apply le_antisymm _ bot_le
  have hi := hF.hausdorffMeasure_image_le (d := (Module.finrank ℝ ℂ : ℝ)) (by positivity) s
  change ν (F '' s) ≤ _ * ν s at hi
  simpa [hνμ hs] using hi

private theorem jacobian_change_ae {F : ℂ → ℂ} {K : ℝ≥0} (hf : LipschitzWith K F)
    (bij : Function.Bijective F) (g : ℂ → ℝ) :
    (∫ w, g w) = ∫ x, |(fderiv ℝ F x).det| * g (F x) := by
  let s := {x : ℂ | DifferentiableAt ℝ F x}
  have hm : MeasurableSet s := measurableSet_of_differentiableAt ℝ F
  have hs : ∀ᵐ x : ℂ, x ∈ s := hf.ae_differentiableAt
  have hi : ∀ᵐ w : ℂ, w ∈ F '' s := by
    change F '' s ∈ ae (volume : Measure ℂ)
    rw [mem_ae_iff, bij.injective.compl_image_eq, bij.surjective.range_eq, compl_univ, union_empty]
    exact lip_image_null hf (mem_ae_iff.mp hs)
  have ch := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ) hm
    (fun x (hx : DifferentiableAt ℝ F x) => hx.hasFDerivAt.hasFDerivWithinAt) bij.injective.injOn g
  simpa only [Measure.restrict_eq_self_of_ae_mem hs, Measure.restrict_eq_self_of_ae_mem hi,
    smul_eq_mul] using ch

private theorem characteristic_lip {m : ℂ → ℂ} {L : ℝ≥0} (hm : LipschitzWith L m) (τ : ℂ) :
    LipschitzWith (1 + ‖τ‖₊*L) (characteristic m τ) :=
  LipschitzWith.of_dist_le_mul fun p q => (characteristic_dist hm τ p q).2

private theorem label_lip {m : ℂ → ℂ} {L : ℝ≥0} (hm : LipschitzWith L m) {τ : ℂ}
    (ht : ‖τ‖*L < 1) : LipschitzWith (Real.toNNReal (1-‖τ‖*L)⁻¹) (inputLabel m τ) := by
  have invR : Function.RightInverse (inputLabel m τ) (characteristic m τ) :=
    Function.rightInverse_invFun (characteristic_bijective hm ht).surjective
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have hp := (characteristic_dist hm τ (inputLabel m τ p) (inputLabel m τ q)).1
  rw [invR p, invR q] at hp
  have a := sub_pos.mpr ht
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr a.le), le_inv_mul_iff₀ a]
  exact hp

private theorem transported_derivative_ae {m : ℂ → ℂ} {L : ℝ≥0} (hm : LipschitzWith L m) {τ : ℂ}
    (ht : ‖τ‖*L < 1) :
    ∀ᵐ x : ℂ, |(fderiv ℝ (characteristic m τ) x).det| *
      cauchyDivergence (m ∘ inputLabel m τ) (characteristic m τ x) = cauchyDivergence m x := by
  let F := characteristic m τ
  let G := inputLabel m τ
  let n := m ∘ G
  have hil : Function.LeftInverse G F := Function.leftInverse_invFun (characteristic_bijective hm ht).injective
  have hir : Function.RightInverse G F := Function.rightInverse_invFun (characteristic_bijective hm ht).surjective
  have hG := label_lip hm ht
  have hn : ∀ᵐ x : ℂ, DifferentiableAt ℝ n (F x) := by
    let s := {w : ℂ | DifferentiableAt ℝ n w}
    have hs : ∀ᵐ w : ℂ, w ∈ s := (hm.comp hG).ae_differentiableAt
    have hi : F ⁻¹' sᶜ = G '' sᶜ := by
      ext x
      exact ⟨fun hx => ⟨F x,hx,hil x⟩,fun ⟨y,hy,e⟩ => e ▸ (show F (G y) ∈ sᶜ by rw [hir]; exact hy)⟩
    change F ⁻¹' s ∈ ae (volume : Measure ℂ)
    rw [mem_ae_iff, ← preimage_compl, hi]
    exact lip_image_null hG (mem_ae_iff.mp hs)
  filter_upwards [hm.ae_differentiableAt (μ := (volume : Measure ℂ)),hn] with x hx hy
  let A := fderiv ℝ m x
  let B := fderiv ℝ n (F x)
  have hd : HasFDerivAt F (jac τ A) x :=
    (hasFDerivAt_id x).sub ((ContinuousLinearMap.mul ℝ ℂ τ).hasFDerivAt.comp x hx.hasFDerivAt)
  have he : n ∘ F = m := funext (fun y => congrArg m (hil y))
  have hB : HasFDerivAt m (B.comp (jac τ A)) x := he ▸ (hy.hasFDerivAt.comp x hd)
  have hA : A = B.comp (jac τ A) := hB.fderiv
  have hp := jac_det_positive τ A ((mul_le_mul_of_nonneg_left
    (norm_fderiv_le_of_lipschitz ℝ hm) (norm_nonneg τ)).trans_lt ht)
  change |(fderiv ℝ F x).det| * ((B 1).re - (B I).im) = (A 1).re - (A I).im
  rw [hd.fderiv, abs_of_pos hp]
  apply jac_density
  intro v
  exact congrArg (fun M : ℂ →L[ℝ] ℂ => M v) hA

/-- In the coordinates of the input, the transported Cauchy divergence multiplied
by the Jacobian recovers the input density almost everywhere. -/
theorem characteristic_density_ae (μ : FiniteMeasure ℂ) {C L : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (hm : LipschitzWith L (inputCauchyTransform μ))
    {τ : ℂ} (ht : ‖τ‖*L < 1) :
    let m := inputCauchyTransform μ
    ∀ᵐ x : ℂ, |(fderiv ℝ (characteristic m τ) x).det| *
      cauchyDivergence (m ∘ inputLabel m τ) (characteristic m τ x) =
        2 * Real.pi * ((μ : Measure ℂ).rnDeriv volume x).toReal := by
  filter_upwards [transported_derivative_ae hm ht, cauchyDivergence_input_ae μ hμ hm]
    with x hJ hρ using hJ.trans hρ

/-- The almost-everywhere Cauchy divergence transforms by the exact real Jacobian
of the complex characteristic, for every measurable test for which the integrals
are used (the Bochner identity itself needs no integrability hypothesis). -/
theorem characteristic_divergence_change_of_variables {m : ℂ → ℂ} {L : ℝ≥0} (hm : LipschitzWith L m)
    {τ : ℂ} (ht : ‖τ‖*L < 1) (ψ : ℂ → ℝ) :
    (∫ w, cauchyDivergence (m ∘ inputLabel m τ) w * ψ w) =
      ∫ x, cauchyDivergence m x * ψ (characteristic m τ x) := by
  rw [jacobian_change_ae (characteristic_lip hm τ) (characteristic_bijective hm ht)]
  apply integral_congr_ae
  filter_upwards [transported_derivative_ae hm ht] with x hx
  rw [← mul_assoc, hx]

private theorem characteristic_spatial_deriv {U : ℂ → ℝ} {m : ℂ → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) (hU : ∀ z, HasFDerivAt U (realDifferential (m z)) z)
    {τ : ℂ} (ht : ‖τ‖*L < 1) (w : ℂ) :
    HasFDerivAt (characteristicPotential U m τ) (realDifferential (m (inputLabel m τ w))) w := by
  have h := (characteristic_derivative hm hU (τ,w) ht).comp w (hasFDerivAt_prodMk_right τ w)
  apply h.congr_fderiv
  ext v
  simp [characteristicDifferential_apply, ContinuousLinearMap.comp_apply]

/-- The Riesz measure of the short-time characteristic potential is the push-forward
of the bounded-area input under `p ↦ p − τ m(p)`. The identity holds for all complex
times in the Lipschitz disk and all compactly supported twice differentiable tests. -/
theorem characteristicPotential_riesz_pushforward_of_gradient (μ : FiniteMeasure ℂ) {C L : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (hm : LipschitzWith L (inputCauchyTransform μ))
    {U : ℂ → ℝ} (hU : ∀ z, HasFDerivAt U (realDifferential (inputCauchyTransform μ z)) z)
    {τ : ℂ} (ht : ‖τ‖*L < 1) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    (∫ w, characteristicPotential U (inputCauchyTransform μ) τ w * (Δ ψ) w) =
      2 * Real.pi * ∫ w, ψ w ∂(Measure.map (characteristic (inputCauchyTransform μ) τ) (μ : Measure ℂ)) := by
  let m := inputCauchyTransform μ
  let F := characteristic m τ
  let n := m ∘ inputLabel m τ
  have hn : LipschitzWith _ n := hm.comp (label_lip hm ht)
  have hV := characteristic_spatial_deriv hm hU ht
  have ha : (μ : Measure ℂ) ≪ volume :=
    Measure.absolutelyContinuous_of_le_smul (c := (C : ENNReal)) hμ
  rw [integral_laplacian_eq_cauchyDivergence hn hV hψ hs,
    characteristic_divergence_change_of_variables hm ht ψ]
  calc
    _ = ∫ x, (2 * Real.pi) * (((μ : Measure ℂ).rnDeriv volume x).toReal * ψ (F x)) := by
      apply integral_congr_ae
      filter_upwards [cauchyDivergence_input_ae μ hμ hm] with x hx
      change cauchyDivergence (inputCauchyTransform μ) x * ψ (F x) = _
      rw [hx, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, integral_toReal_rnDeriv_mul ha,
        integral_map (characteristic_lip hm τ).continuous.measurable.aemeasurable
          hψ.continuous.aestronglyMeasurable]

theorem characteristicPotential_riesz_pushforward (μ : FiniteMeasure ℂ) {C L : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (hm : LipschitzWith L (inputCauchyTransform μ))
    {τ : ℂ} (ht : ‖τ‖*L < 1) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    (∫ w, characteristicPotential (normalizedPotential μ) (inputCauchyTransform μ) τ w * (Δ ψ) w) =
      2 * Real.pi * ∫ w, ψ w ∂(Measure.map (characteristic (inputCauchyTransform μ) τ) (μ : Measure ℂ)) :=
  characteristicPotential_riesz_pushforward_of_gradient μ hμ hm
    (normalizedPotential_hasFDerivAt_of_bounded_density μ hμ hm) ht hψ hs

/-- In output coordinates the Cauchy divergence is the area density of
the transported measure, with the planar logarithmic normalization. -/
theorem characteristic_pushforward_density_ae (μ : FiniteMeasure ℂ) {C L : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (hm : LipschitzWith L (inputCauchyTransform μ))
    {τ : ℂ} (ht : ‖τ‖*L < 1) :
    let m := inputCauchyTransform μ
    let ν := Measure.map (characteristic m τ) (μ : Measure ℂ)
    ν ≪ volume ∧ cauchyDivergence (m ∘ inputLabel m τ) =ᵐ[volume] fun w =>
      2 * Real.pi * (ν.rnDeriv volume w).toReal := by
  let m := inputCauchyTransform μ
  let F := characteristic m τ
  let G := inputLabel m τ
  let ν := Measure.map F (μ : Measure ℂ)
  have hG := label_lip hm ht
  have hil : Function.LeftInverse G F := Function.leftInverse_invFun (characteristic_bijective hm ht).injective
  have hν : ν ≪ volume := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hnull
    rw [show ν = Measure.map F (μ : Measure ℂ) from rfl,
      Measure.map_apply (characteristic_lip hm τ).continuous.measurable hs]
    apply (Measure.absolutelyContinuous_of_le_smul (c := (C : ENNReal)) hμ)
    have hpre : F ⁻¹' s ⊆ G '' s := fun x hx => ⟨F x, hx, hil x⟩
    exact measure_mono_null hpre (lip_image_null hG hnull)
  refine ⟨hν, ?_⟩
  apply ae_eq_of_integral_contDiff_smul_eq (cauchyDivergence_locallyIntegrable (hm.comp hG))
    ((Measure.integrable_toReal_rnDeriv (μ := ν) (ν := volume)).const_mul _).locallyIntegrable
  intro ψ hψ hs
  have h2 : ContDiff ℝ 2 ψ := contDiff_infty.mp hψ 2
  simp only [smul_eq_mul]
  calc
    _ = ∫ z, cauchyDivergence (m ∘ G) z * ψ z := by
      change (∫ z, ψ z * cauchyDivergence (m ∘ G) z) = _
      simp_rw [mul_comm (ψ _)]
    _ = ∫ w, characteristicPotential (normalizedPotential μ) m τ w * (Δ ψ) w :=
      (integral_laplacian_eq_cauchyDivergence (hm.comp hG)
        (characteristic_spatial_deriv hm (normalizedPotential_hasFDerivAt_of_bounded_density μ hμ hm) ht)
        h2 hs).symm
    _ = 2 * Real.pi * ∫ w, ψ w ∂ν := characteristicPotential_riesz_pushforward μ hμ hm ht h2 hs
    _ = ∫ w, (2 * Real.pi) * ((ν.rnDeriv volume w).toReal * ψ w) := by
      rw [integral_const_mul, integral_toReal_rnDeriv_mul hν]
    _ = _ := by apply integral_congr_ae; exact .of_forall fun _ => by ring

/-- The same push-forward for the ordinary logarithmic potential of the compact
input in the additive Hall–Ho conjecture. -/
theorem ordinary_characteristicPotential_riesz_pushforward (μ : FiniteMeasure ℂ) {C L : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (hm : LipschitzWith L (inputCauchyTransform μ))
    {R : ℝ} (hb : ∀ᵐ b ∂(μ : Measure ℂ), ‖b‖ ≤ R)
    {τ : ℂ} (ht : ‖τ‖*L < 1) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    (∫ w, characteristicPotential (fun z => ∫ b, Real.log ‖z-b‖ ∂(μ : Measure ℂ))
      (inputCauchyTransform μ) τ w * (Δ ψ) w) =
      2 * Real.pi * ∫ w, ψ w ∂(Measure.map (characteristic (inputCauchyTransform μ) τ) (μ : Measure ℂ)) :=
  characteristicPotential_riesz_pushforward_of_gradient μ hμ hm
    (ordinaryPotential_hasFDerivAt_of_bounded_density μ hμ hm hb) ht hψ hs

end ZeroEvolution
