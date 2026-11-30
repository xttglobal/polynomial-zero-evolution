/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HallHoInput
import ZeroEvolution.RieszIdentity
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

noncomputable section
open MeasureTheory Set Complex Filter InnerProductSpace
open scoped Topology NNReal Laplacian ContDiff
namespace ZeroEvolution

/-- The Laplacian density of a potential with complex Cauchy gradient `m`. -/
def cauchyDivergence (m : ℂ → ℂ) (x : ℂ) : ℝ :=
  (fderiv ℝ m x 1).re - (fderiv ℝ m x I).im

private def directional (v : ℂ) (ψ : ℂ → ℝ) (x : ℂ) := fderiv ℝ ψ x v

private theorem direction_contDiff {n : ℕ} {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (n+1 : ℕ) ψ)
    (v : ℂ) : ContDiff ℝ n (directional v ψ) :=
  (hψ.fderiv_right (m := n) (by simp)).clm_apply contDiff_const

private theorem lap_directional {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (z : ℂ) :
    (Δ ψ) z = directional 1 (directional 1 ψ) z + directional I (directional I ψ) z := by
  have hc : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have h (v : ℂ) : directional v (directional v ψ) z = fderiv ℝ (fderiv ℝ ψ) z v v := by
    unfold directional
    rw [fderiv_clm_apply (u := fun _ => v) ((hc.differentiable (by norm_num)) z)
      (differentiableAt_const _)]
    simp
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, h]

private def secondDensity (m : ℂ → ℂ) (v z : ℂ) := realDifferential v (fderiv ℝ m z v)

private theorem ae_secondDensity {m : ℂ → ℂ} {L : ℝ≥0} (hm : LipschitzWith L m) (v : ℂ) :
    (fun z => lineDeriv ℝ (fun w => realDifferential v (m w)) z v) =ᵐ[volume] secondDensity m v := by
  filter_upwards [hm.ae_differentiableAt (μ := (volume : Measure ℂ))] with z hz
  have h := (realDifferential v).hasFDerivAt.comp z hz.hasFDerivAt
  exact (h.hasLineDerivAt v).lineDeriv

private theorem secondDensity_locallyIntegrable {m : ℂ → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) (v : ℂ) : LocallyIntegrable (secondDensity m v) volume :=
  (((realDifferential v).lipschitz.comp hm).locallyIntegrable_lineDeriv v).congr (ae_secondDensity hm v)

private theorem density_split (m : ℂ → ℂ) (z : ℂ) :
    cauchyDivergence m z = secondDensity m 1 z + secondDensity m I z := by
  simp [cauchyDivergence, secondDensity, Complex.mul_re, sub_eq_add_neg]

theorem cauchyDivergence_locallyIntegrable {m : ℂ → ℂ} {L : ℝ≥0} (hm : LipschitzWith L m) :
    LocallyIntegrable (cauchyDivergence m) volume :=
  ((secondDensity_locallyIntegrable hm 1).add (secondDensity_locallyIntegrable hm I)).congr
    (.of_forall fun z => (density_split m z).symm)

private theorem ibp_twice {U : ℂ → ℝ} {m : ℂ → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) (hU : ∀ z, HasFDerivAt U (realDifferential (m z)) z)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) (v : ℂ) :
    (∫ z, U z * directional v (directional v ψ) z) = ∫ z, secondDensity m v z * ψ z := by
  let q := directional v ψ
  let f := fun z => realDifferential v (m z)
  have hq : ContDiff ℝ 1 q := direction_contDiff hψ v
  have hq' := (direction_contDiff (n := 0) hq v).continuous
  have hqs : HasCompactSupport q := hs.fderiv_apply ℝ v
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun z => (hU z).continuousAt
  have hl : LipschitzWith _ f := (realDifferential v).lipschitz.comp hm
  have hf (z) : fderiv ℝ U z v = f z := by rw [(hU z).fderiv]; simp [f, mul_comm]
  have h₁ : (∫ z : ℂ, U z * directional v q z) = -(∫ z, f z * q z) := by
    simp_rw [← hf]
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · simp_rw [hf]
      exact (hl.continuous.mul hq.continuous).integrable_of_hasCompactSupport hqs.mul_left
    · exact (hc.mul hq').integrable_of_hasCompactSupport (hqs.fderiv_apply ℝ v).mul_left
    · exact (hc.mul hq.continuous).integrable_of_hasCompactSupport hqs.mul_left
    · exact fun z _ => (hU z).differentiableAt
    · exact fun z _ => hq.differentiable (by norm_num) z
  obtain ⟨K,hψl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hψ (by norm_num)
  have h₂ := hl.integral_lineDeriv_mul_eq (μ := (volume : Measure ℂ)) hψl hs v
  have hdψ (z) : lineDeriv ℝ ψ z (-v) = - q z := by
    rw [((hψ.differentiable (by norm_num)) z).lineDeriv_eq_fderiv, map_neg]
    rfl
  simp_rw [hdψ, neg_mul, mul_comm (q _) (f _)] at h₂
  rw [integral_neg] at h₂
  rw [h₁, ← h₂]
  apply integral_congr_ae
  filter_upwards [ae_secondDensity hm v] with z hz using congrArg (· * ψ z) hz

/-- Green's identity for a potential with a Lipschitz Cauchy gradient. The
potential may grow at infinity and its classical Hessian need exist only almost everywhere. -/
theorem integral_laplacian_eq_cauchyDivergence {U : ℂ → ℝ} {m : ℂ → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) (hU : ∀ z, HasFDerivAt U (realDifferential (m z)) z)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    (∫ z, U z * (Δ ψ) z) = ∫ z, cauchyDivergence m z * ψ z := by
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun z => (hU z).continuousAt
  have hi (v : ℂ) : Integrable (fun z => U z * directional v (directional v ψ) z) :=
    (hc.mul (direction_contDiff (n := 0) (direction_contDiff (n := 1) hψ v) v).continuous).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ v).fderiv_apply ℝ v).mul_left
  have hj (v : ℂ) : Integrable (fun z => secondDensity m v z * ψ z) :=
    (secondDensity_locallyIntegrable hm v).integrable_smul_right_of_hasCompactSupport hψ.continuous hs
  simp_rw [lap_directional hψ, mul_add, density_split, add_mul]
  rw [integral_add (hi 1) (hi I), integral_add (hj 1) (hj I),
    ibp_twice hm hU hψ hs 1, ibp_twice hm hU hψ hs I]

/-- The Cauchy divergence is the density of the original bounded-area input,
with the planar logarithmic normalization. -/
theorem cauchyDivergence_input_ae (μ : FiniteMeasure ℂ) {C L : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (hm : LipschitzWith L (inputCauchyTransform μ)) :
    cauchyDivergence (inputCauchyTransform μ) =ᵐ[volume] fun z =>
      2 * Real.pi * ((μ : Measure ℂ).rnDeriv volume z).toReal := by
  have ha : (μ : Measure ℂ) ≪ volume :=
    Measure.absolutelyContinuous_of_le_smul (c := (C : ENNReal)) hμ
  apply ae_eq_of_integral_contDiff_smul_eq (cauchyDivergence_locallyIntegrable hm)
    ((Measure.integrable_toReal_rnDeriv (μ := (μ : Measure ℂ)) (ν := volume)).const_mul _).locallyIntegrable
  intro ψ hψ hs
  have h2 : ContDiff ℝ 2 ψ := contDiff_infty.mp hψ 2
  simp only [smul_eq_mul]
  calc
    _ = ∫ z, cauchyDivergence (inputCauchyTransform μ) z * ψ z := by simp_rw [mul_comm (ψ _)]
    _ = 2 * Real.pi * ∫ z, ψ z ∂(μ : Measure ℂ) :=
      (integral_laplacian_eq_cauchyDivergence hm
        (normalizedPotential_hasFDerivAt_of_bounded_density μ hμ hm) h2 hs).symm.trans
        (normalizedPotential_riesz_identity μ h2 hs)
    _ = ∫ z, (2 * Real.pi) * (((μ : Measure ℂ).rnDeriv volume z).toReal * ψ z) := by
      rw [integral_const_mul, integral_toReal_rnDeriv_mul ha]
    _ = _ := by apply integral_congr_ae; exact .of_forall fun _ => by ring

end ZeroEvolution
