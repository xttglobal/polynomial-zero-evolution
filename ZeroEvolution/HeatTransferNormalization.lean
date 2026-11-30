/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferInput
import ZeroEvolution.HeatTransferPhase
import ZeroEvolution.HarmonicMeasure

noncomputable section
open MeasureTheory Real Complex
open scoped NNReal
namespace ZeroEvolution

/-- The normalized limit law of the augmented inputs satisfies the
same harmonic-measure singularity hypothesis as the original law. -/
theorem augmented_singularToHarmonicMeasure {μ : FiniteMeasure ℂ}
    (hμ : SingularToHarmonicMeasure (μ : Measure ℂ)) (A : ℂ) (q : ℝ≥0) :
    SingularToHarmonicMeasure (((1+2*q)⁻¹ • (μ+(2*q) • point A) : FiniteMeasure ℂ) : Measure ℂ) := by
  intro Ω ho hc hb a ha ω hw
  exact ((hμ Ω ho hc hb a ha ω hw).add_left
    ((dirac_singularToHarmonicMeasure A Ω ho hc hb a ha ω hw).smul_nnreal (2*q))).smul_nnreal _

/-- Combining the Taylor-barrier pole with the exact central-binomial
normalization gives the rational kernel in centered coordinates. -/
theorem augmented_log_normalization {D : ℝ} (hD : 0 < D) (w z : ℂ)
    (ha : z ≠ w+D) (hp : z ≠ w+D/2) :
    2*Real.log ‖z-(w+D)‖-Real.log ‖z-(w+D/2)‖-Real.log 4-Real.log ‖(w+D/2)-(w+D)‖ =
      rationalKernel (-(z-w)/D) := by
  have hD' : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have h₁ : (1:ℂ)+(-(z-w)/D)=(-(z-(w+D)))/D := by field_simp <;> ring
  have h₂ : (1:ℂ)+2*(-(z-w)/D)=(-2*(z-(w+D/2)))/D := by field_simp <;> ring
  have h₃ : (w+D/2)-(w+D) = -(D/2:ℂ) := by ring
  have h₄ : Real.log (4:ℝ) = 2*Real.log 2 := by
    calc Real.log (4:ℝ) = Real.log ((2:ℝ)^2) := by norm_num
         _ = 2*Real.log 2 := by rw [Real.log_pow];norm_num
  have hA : 0 < ‖z-(w+D)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
  have hP : 0 < ‖z-(w+D/2)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  simp only [rationalKernel,h₁,h₂,h₃,norm_div,norm_pow,norm_neg,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD]
  rw [Real.log_div (pow_pos (div_pos hA hD) 2).ne' (div_pos (mul_pos two_pos hP) hD).ne',
    Real.log_pow,Real.log_div hA.ne' hD.ne',Real.log_div (mul_pos two_pos hP).ne' hD.ne',
    Real.log_mul two_ne_zero hP.ne',Real.log_div hD.ne' two_ne_zero,h₄]
  ring

end ZeroEvolution
