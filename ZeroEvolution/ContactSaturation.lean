/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Measures
import Mathlib.Analysis.Complex.Harmonic.Liouville

noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped NNReal ENNReal
namespace ZeroEvolution

/-- If the contact charge has no atom at the cut center, domination by the sum
of the two piece charges and the degree budget force equality away from the
center and exactly the reserved atom there. -/
theorem charge_saturation {m u v : Measure ℂ} [IsFiniteMeasure m] (w : ℂ) (t : ℝ≥0)
    (hdom : m ≤ u+v) (hm : m {w} = 0) (hv : (t : ℝ≥0∞) ≤ v {w})
    (hbudget : (u+v) univ ≤ m univ + t) :
    u + v = m + t • Measure.dirac w := by
  have hs : MeasurableSet ({w} : Set ℂ) := measurableSet_singleton _
  have hmr : m.restrict ({w} : Set ℂ)ᶜ = m := by
    simpa [Measure.restrict_eq_zero.mpr hm] using (Measure.restrict_add_restrict_compl (μ := m) hs)
  have hat : t • Measure.dirac w ≤ (u+v).restrict {w} := by
    rw [Measure.restrict_singleton, ← Measure.coe_nnreal_smul t]
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
    exact hv.trans (by simp)
  have hfull : m + t • Measure.dirac w ≤ u+v := by
    calc
      _ ≤ (u+v).restrict ({w} : Set ℂ)ᶜ + (u+v).restrict {w} :=
        add_le_add (hmr ▸ Measure.restrict_mono (subset_refl _) hdom) hat
      _ = _ := Measure.restrict_compl_add_restrict hs
  apply Eq.symm
  apply Measure.eq_of_le_of_measure_univ_eq hfull
  apply le_antisymm (hfull _)
  simpa using hbudget

/-- A one-sided bound on the harmonic remainder in §3 implies constancy.
Exponentiating its holomorphic completion converts this to ordinary Liouville. -/
theorem harmonic_constant_of_upper_bound {H : ℂ → ℝ} (hH : HarmonicOnNhd H univ)
    {M : ℝ} (hM : ∀ z, H z ≤ M) : ∀ z, H z = H 0 := by
  obtain ⟨F, ha, hre⟩ := hH.exists_analyticOnNhd_univ_re_eq
  have hf : Differentiable ℂ F := fun z => (ha z (mem_univ z)).differentiableAt
  have hb : Bornology.IsBounded (range (Complex.exp ∘ F)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.exp M, ?_⟩
    rintro _ ⟨z,rfl⟩
    simpa [Function.comp_apply, Complex.norm_exp, ← hre] using hM z
  intro z
  have he := (Complex.differentiable_exp.comp hf).apply_eq_apply_of_bounded hb z 0
  have he' := congrArg norm he
  simpa [Function.comp_apply, Complex.norm_exp, ← hre] using he'

end ZeroEvolution
