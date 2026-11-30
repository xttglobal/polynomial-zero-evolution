/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HallHoOrdinary
import ZeroEvolution.HallHoPushforward
import ZeroEvolution.PotentialUniqueness

noncomputable section
open Filter Set Polynomial MeasureTheory Real Complex InnerProductSpace
open scoped Topology ContDiff Laplacian NNReal
namespace ZeroEvolution

private theorem ordinary_riesz_identity (η : FiniteMeasure ℂ) {R : ℝ}
    (hR : ∀ᵐ z ∂(η:Measure ℂ), ‖z‖ ≤ R) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    ∫ z, ordinaryLogPotential η z*(Δ ψ) z = 2*Real.pi*∫ z, ψ z ∂(η:Measure ℂ) := by
  let A := ∫ b, log (max 1 ‖b‖) ∂(η:Measure ℂ)
  have hi := integrable_potential_test η (continuous_test_laplacian hψ) (compactSupport_test_laplacian hψ hs)
  have hc := (continuous_test_laplacian hψ).integrable_of_hasCompactSupport (μ := volume)
    (compactSupport_test_laplacian hψ hs)
  rw [← normalizedPotential_riesz_identity η hψ hs]
  calc
    _ = ∫ z, normalizedPotential η z*(Δ ψ) z + A*(Δ ψ) z := by
      apply integral_congr_ae
      filter_upwards [canonicalPotential_ae η] with z hz
      rw [ordinaryLogPotential_of_finite η hR (hz ▸ EReal.coe_ne_bot _),add_mul]
    _ = _ := by rw [integral_add hi (hc.const_mul A),integral_const_mul,integral_test_laplacian_eq_zero hψ hs,mul_zero,add_zero]

/-- Identifies the output measure once its ordinary potential is the
characteristic potential. -/
theorem hallHo_measure_of_ordinary_formula (μ η : FiniteMeasure ℂ) {L : ℝ≥0}
    (hm : LipschitzWith L (inputCauchyTransform μ)) {R S : ℝ}
    (hμ : ∀ᵐ z ∂(μ:Measure ℂ), ‖z‖ ≤ R) (hη : ∀ᵐ z ∂(η:Measure ℂ), ‖z‖ ≤ S)
    {τ : ℂ} (ht : ‖τ‖*L < 1) (he : ∀ p, ordinaryLogPotential η (characteristic (inputCauchyTransform μ) τ p) =
      ordinaryLogPotential μ p - (τ*(inputCauchyTransform μ p)^2).re/2) :
    η = μ.map (characteristic (inputCauchyTransform μ) τ) := by
  let m := inputCauchyTransform μ
  have he' : ordinaryLogPotential η = characteristicPotential (ordinaryLogPotential μ) m τ := by
    funext w
    obtain ⟨p,rfl⟩ := (characteristic_bijective hm ht).surjective w
    rw [characteristicPotential_at hm _ ht,he]
  apply FiniteMeasure.toMeasure_injective
  apply measure_ext_tests
  intro ψ hψ hs
  have h2 := contDiff_infty.mp hψ 2
  apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
  rw [← ordinary_riesz_identity η hη h2 hs,he',FiniteMeasure.toMeasure_map]
  exact ordinary_characteristicPotential_riesz_pushforward μ (boundedDensity_of_lipschitz_inputCauchyTransform μ hm)
    hm hμ ht h2 hs

/-- All output laws at fixed complex times and the ordinary-potential,
measure, differential and Wirtinger conclusions on the open short-time disk.
The single differentiation input is shared by the deterministic heat theorem. -/
theorem hallHo_output_of_derivative_barrier (H : DerivativeBarrierLowerAtNonatoms)
    (μ : FiniteMeasure ℂ) (hmass : μ.mass = 1) {L : ℝ≥0} (hm : LipschitzWith L (inputCauchyTransform μ))
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ᵐ z ∂(μ:Measure ℂ), ‖z‖ ≤ R) :
    ∃ ν : ℂ → FiniteMeasure ℂ,
      (∀ τ, (ν τ).mass = 1 ∧ ∀ P : ℕ → ℂ[X], Prepares P μ →
        Tendsto (fun n => zeroMeasure n (heat n τ (P n))) atTop (𝓝 (ν τ))) ∧
      (∀ τ, ‖τ‖*L < 1 → ν τ = μ.map (characteristic (inputCauchyTransform μ) τ) ∧
        (∀ p, ordinaryLogPotential (ν τ) (characteristic (inputCauchyTransform μ) τ p) =
          ordinaryLogPotential μ p - (τ*(inputCauchyTransform μ p)^2).re/2) ∧
        (∀ w, HasFDerivAt (ordinaryLogPotential (ν τ))
          (realDifferential (inputCauchyTransform μ (inputLabel (inputCauchyTransform μ) τ w))) w) ∧
        LipschitzWith (L/(1-‖τ‖₊*L)) (fun w => inputCauchyTransform μ (inputLabel (inputCauchyTransform μ) τ w))) ∧
      (∀ x : ℂ × ℂ, ‖x.1‖*L < 1 →
        let D := fderiv ℝ (fun y : ℂ × ℂ => 2*ordinaryLogPotential (ν y.1) y.2) x
        wirtingerComponent D (1,0) (I,0) = (wirtingerComponent D (0,1) (0,I))^2/2) := by
  let m := inputCauchyTransform μ
  obtain ⟨P,hP⟩ := exists_preparation μ hmass
  have hu := ordinaryPotential_hasFDerivAt_of_lipschitz_inputCauchyTransform μ hm hs
  choose ν hmass' hν using deterministic_heat_law_of_derivative_barrier H hP (lipschitzInput_singularToHarmonicMeasure μ hm)
  have he {τ : ℂ} (ht : ‖τ‖*L < 1) (p : ℂ) : ordinaryLogPotential (ν τ) (characteristic m τ p) =
      ordinaryLogPotential μ p-(τ*(m p)^2).re/2 := by
    obtain ⟨η,_,hw,hf⟩ := hallHo_short_time_of_derivative_barrier H μ hmass hm hR hs ht
    have eq : η=ν τ := tendsto_nhds_unique (hw P hP) (hν τ P hP)
    exact eq ▸ hf p
  have hfun {τ : ℂ} (ht : ‖τ‖*L < 1) : ordinaryLogPotential (ν τ) = characteristicPotential (ordinaryLogPotential μ) m τ := by
    funext w
    obtain ⟨p,rfl⟩ := (characteristic_bijective hm ht).surjective w
    rw [he ht,characteristicPotential_at hm _ ht]
  refine ⟨ν,fun τ => ⟨hmass' τ,hν τ⟩,?_,?_⟩
  · intro τ ht
    have hη := hP.compact_heat_output hR hs τ (hν τ)
    refine ⟨hallHo_measure_of_ordinary_formula μ _ hm hs hη ht (he ht),he ht,?_,characteristic_gradient_lipschitz hm ht⟩
    intro w
    rw [hfun ht]
    apply ((characteristic_derivative hm hu (τ,w) ht).comp w (hasFDerivAt_prodMk_right τ w)).congr_fderiv
    ext v
    simp [characteristicDifferential_apply,ContinuousLinearMap.comp_apply]
  · intro x hx
    have e : (fun y : ℂ × ℂ => 2*ordinaryLogPotential (ν y.1) y.2) =ᶠ[𝓝 x]
        (fun y => 2*characteristicPotential (ordinaryLogPotential μ) m y.1 y.2) := by
      have hc : Continuous (fun y : ℂ × ℂ => ‖y.1‖*(L:ℝ)) := continuous_fst.norm.mul continuous_const
      filter_upwards [(hc.tendsto x).eventually_lt_const hx] with y hy
      rw [hfun hy]
    dsimp only
    rw [e.fderiv_eq]
    exact characteristic_pde hm hu x hx

end ZeroEvolution
