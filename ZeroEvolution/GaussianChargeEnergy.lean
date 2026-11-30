/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Real Complex
open scoped RealInnerProductSpace ComplexConjugate Topology
namespace ZeroEvolution

/-- Interaction of two positive measures with a radial kernel. -/
def radialInteraction (μ ν : Measure ℂ) (K : ℝ → ℝ) : ℝ :=
  ∫ p : ℂ × ℂ, K ‖p.1-p.2‖ ∂μ.prod ν

/-- Bilinear expansion of the self-interaction of the signed charge μ−ν. -/
def chargeInteraction (μ ν : Measure ℂ) (K : ℝ → ℝ) : ℝ :=
  radialInteraction μ μ K - radialInteraction μ ν K - radialInteraction ν μ K + radialInteraction ν ν K

private def phase (x y : ℂ) : ℂ := Complex.exp ((⟪x,y⟫ : ℂ)*I)

private theorem norm_phase (x y : ℂ) : ‖phase x y‖=1 := by simp [phase,Complex.norm_exp]

private theorem gaussian_open_pos : (stdGaussian ℂ).IsOpenPosMeasure := by
  letI : (gaussianReal 0 1).IsOpenPosMeasure := ⟨fun U hU hn e =>
    hU.measure_ne_zero volume hn ((gaussianReal_absolutelyContinuous' 0 one_ne_zero) e)⟩
  let b := stdOrthonormalBasis ℝ ℂ
  unfold stdGaussian
  apply Continuous.isOpenPosMeasure_map (by fun_prop)
  intro z
  exact ⟨fun i => b.repr z i,b.sum_repr z⟩

private theorem scaled_phase (s : ℝ) (x y ξ : ℂ) :
    phase ξ (s • (x-y)) = phase x (s • ξ)*conj (phase y (s • ξ)) := by
  simp only [phase,← Complex.exp_conj,← Complex.exp_add,real_inner_smul_right,inner_sub_right,
    map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub,
    real_inner_comm ξ x,real_inner_comm ξ y]
  congr 1
  ring

private def fourierProduct (μ ν : Measure ℂ) (s : ℝ) (ξ : ℂ) : ℂ :=
  charFun μ (s • ξ)*conj (charFun ν (s • ξ))

private theorem fourierProduct_integrable (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : ℝ) :
    Integrable (fourierProduct μ ν s) (stdGaussian ℂ) := by
  apply (integrable_const (μ := stdGaussian ℂ) (μ.real univ*ν.real univ)).mono'
  · have hscale : Continuous (fun ξ : ℂ => s • ξ) := continuous_const_smul s
    exact (((continuous_charFun (μ := μ)).comp hscale).mul
      (Complex.continuous_conj.comp ((continuous_charFun (μ := ν)).comp hscale))).aestronglyMeasurable
  · apply ae_of_all
    intro ξ
    simp only [fourierProduct,norm_mul,Complex.norm_conj]
    exact mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) (measureReal_nonneg)

private theorem gaussian_pair (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    radialInteraction μ ν (fun r => Real.exp (-t*r^2)) =
      ∫ ξ, (fourierProduct μ ν (Real.sqrt (2*t)) ξ).re ∂stdGaussian ℂ := by
  let s := Real.sqrt (2*t)
  let γ := stdGaussian ℂ
  let F (p : ℂ × ℂ) (ξ : ℂ) := phase ξ (s • (p.1-p.2))
  have hF : Integrable (Function.uncurry F) ((μ.prod ν).prod γ) :=
    (integrable_const (1:ℝ)).mono' (by unfold F phase Function.uncurry; fun_prop)
      (.of_forall fun _ => (norm_phase ..).le)
  have hG (p : ℂ × ℂ) : ∫ ξ, F p ξ ∂γ = (Real.exp (-t*‖p.1-p.2‖^2):ℂ) := by
    change charFun (stdGaussian ℂ) (s • (p.1-p.2)) = _
    rw [charFun_stdGaussian,Complex.ofReal_exp]
    congr 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    push_cast
    rw [mul_pow,← Complex.ofReal_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*t)]
    push_cast
    ring
  have hP (ξ : ℂ) : ∫ p : ℂ × ℂ, F p ξ ∂μ.prod ν = fourierProduct μ ν s ξ := by
    calc
      _ = ∫ p : ℂ × ℂ, phase p.1 (s • ξ)*conj (phase p.2 (s • ξ)) ∂μ.prod ν :=
        integral_congr_ae (.of_forall fun p => scaled_phase s p.1 p.2 ξ)
      _ = (∫ x, phase x (s • ξ) ∂μ) * ∫ y, conj (phase y (s • ξ)) ∂ν :=
        integral_prod_mul (fun x => phase x (s • ξ)) (fun y => conj (phase y (s • ξ)))
      _ = _ := by rw [integral_conj]; rfl
  have hC : (radialInteraction μ ν (fun r => Real.exp (-t*r^2)):ℂ) = ∫ ξ, fourierProduct μ ν s ξ ∂γ := by
    rw [radialInteraction,← integral_complex_ofReal]
    simpa only [hG,hP] using integral_integral_swap hF
  have hh := congrArg Complex.re hC
  exact hh.trans (integral_re (fourierProduct_integrable μ ν s)).symm

private theorem gaussian_charge (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    chargeInteraction μ ν (fun r => Real.exp (-t*r^2)) =
      ∫ ξ, ‖charFun μ (Real.sqrt (2*t) • ξ)-charFun ν (Real.sqrt (2*t) • ξ)‖^2 ∂stdGaussian ℂ := by
  simp only [chargeInteraction,gaussian_pair _ _ ht]
  let s := Real.sqrt (2*t)
  have hI (m n : Measure ℂ) [IsFiniteMeasure m] [IsFiniteMeasure n] :
      Integrable (fun ξ => (fourierProduct m n (Real.sqrt (2*t)) ξ).re) (stdGaussian ℂ) :=
    (fourierProduct_integrable m n s).re
  let A (m n : Measure ℂ) (ξ : ℂ) := (fourierProduct m n (Real.sqrt (2*t)) ξ).re
  have h12 : Integrable (fun ξ => A μ μ ξ-A μ ν ξ) (stdGaussian ℂ) := (hI μ μ).sub (hI μ ν)
  have h123 : Integrable (fun ξ => A μ μ ξ-A μ ν ξ-A ν μ ξ) (stdGaussian ℂ) := h12.sub (hI ν μ)
  trans ∫ ξ, A μ μ ξ-A μ ν ξ-A ν μ ξ+A ν ν ξ ∂stdGaussian ℂ
  · rw [integral_add h123 (hI ν ν),integral_sub h12 (hI ν μ),integral_sub (hI μ μ) (hI μ ν)]
  dsimp only [A]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  simp only [fourierProduct,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

theorem gaussian_charge_nonneg (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    0 ≤ chargeInteraction μ ν (fun r => Real.exp (-t*r^2)) := by
  rw [gaussian_charge μ ν ht]
  exact integral_nonneg fun _ => sq_nonneg _

theorem eq_of_gaussian_charge_zero (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {t : ℝ} (ht : 0 < t) (h : chargeInteraction μ ν (fun r => Real.exp (-t*r^2)) = 0) : μ=ν := by
  letI := gaussian_open_pos
  let s := Real.sqrt (2*t)
  have hs : 0 < s := sqrt_pos.mpr (by positivity)
  let A (ξ : ℂ) := charFun μ (s • ξ)
  let B (ξ : ℂ) := charFun ν (s • ξ)
  have hA : Continuous A := continuous_charFun.comp (continuous_const_smul s)
  have hB : Continuous B := continuous_charFun.comp (continuous_const_smul s)
  have hI : Integrable (fun ξ => ‖A ξ-B ξ‖^2) (stdGaussian ℂ) := by
    apply (integrable_const ((μ.real univ+ν.real univ)^2)).mono' ((hA.sub hB).norm.pow 2).aestronglyMeasurable
    apply ae_of_all
    intro ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))) _
  rw [gaussian_charge μ ν ht] at h
  have he := (integral_eq_zero_iff_of_nonneg (fun ξ => sq_nonneg _) hI).mp h
  have eq := Measure.eq_of_ae_eq (μ := stdGaussian ℂ) (f := A) (g := B)
    (he.mono fun ξ hξ => sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hξ))) hA hB
  apply Measure.ext_of_charFun
  funext ξ
  have hh := congrFun eq (s⁻¹ • ξ)
  simpa only [A,B,smul_smul,mul_inv_cancel₀ hs.ne',one_smul] using hh

end ZeroEvolution

