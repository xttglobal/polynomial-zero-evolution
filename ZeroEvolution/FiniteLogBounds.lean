/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.LogEnergyScales
import ZeroEvolution.CompactLogFarField

noncomputable section
open Set Filter MeasureTheory Real
namespace ZeroEvolution

/-- A uniform lower bound for the potential on the first compact charge
makes the mutual logarithmic energy finite, including on the diagonal. -/
theorem finiteLogInteraction_of_lower_bound (μ ν : FiniteMeasure ℂ) {R b : ℝ}
    (hμ : ∀ᵐ a ∂(μ:Measure ℂ), ‖a‖ ≤ R) (hν : ∀ᵐ a ∂(ν:Measure ℂ), ‖a‖ ≤ R)
    (hl : ∀ᵐ a ∂(μ:Measure ℂ), (b:EReal) ≤ canonicalPotential ν a) :
    FiniteLogInteraction (μ:Measure ℂ) (ν:Measure ℂ) := by
  let K (p : ℂ × ℂ) := log ‖p.1-p.2‖
  let O := ∫ y, log (max 1 ‖y‖) ∂(ν:Measure ℂ)
  have hK : Measurable K := Real.measurable_log.comp (show Measurable (fun p : ℂ × ℂ => ‖p.1-p.2‖) by fun_prop)
  have hf : ∀ᵐ a ∂(μ:Measure ℂ), canonicalPotential ν a ≠ ⊥ :=
    hl.mono fun a ha => ne_bot_of_gt ((EReal.bot_lt_coe b).trans_le ha)
  constructor
  · apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
    exact hf.mono fun a ha => (no_atom_of_finite_potential ν a ha).mono fun y hy => Ne.symm hy
  change Integrable K _
  apply (integrable_prod_iff hK.aestronglyMeasurable).mpr
  have hk : ∀ᵐ a ∂(μ:Measure ℂ), Integrable (fun y => K (a,y)) (ν:Measure ℂ) := by
    filter_upwards [hf] with a ha
    exact ((finite_potential_value ν a ha).1.add (compact_log_offset_integrable ν hν)).congr
      (.of_forall fun y => sub_add_cancel ..)
  refine ⟨hk,?_⟩
  let C := 2*max 0 R
  apply (integrable_const (2*C*(ν:Measure ℂ).real univ-b-O)).mono' hK.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hμ,hl,hf,hk] with a ha hlow hfinite hi
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have H := (finite_potential_value ν a hfinite).2
  rw [H,EReal.coe_le_coe_iff] at hlow
  have hp : b+O ≤ ∫ y, K (a,y) ∂(ν:Measure ℂ) := by
    change b+O ≤ ordinaryLogPotential ν a
    rw [ordinaryLogPotential_of_finite ν hν hfinite]
    exact add_le_add hlow (le_refl O)
  have hU : ∀ᵐ y ∂(ν:Measure ℂ), ‖K (a,y)‖ ≤ 2*C-K (a,y) := by
    filter_upwards [hν] with y hy
    have hle : K (a,y) ≤ C := (log_le_self (norm_nonneg _)).trans ((norm_sub_le a y).trans (by
      dsimp [C]; linarith [le_max_right (0:ℝ) R]))
    rw [Real.norm_eq_abs,abs_le]
    have hC : 0 ≤ C := mul_nonneg (by norm_num) (le_max_left ..)
    constructor <;> linarith
  have hI := integral_mono_ae hi.norm ((integrable_const (2*C)).sub hi) hU
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (integrable_const _) hi,integral_const,smul_eq_mul] at hI
  linarith

end ZeroEvolution
