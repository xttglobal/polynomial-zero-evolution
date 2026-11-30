/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Tightness
import ZeroEvolution.NormalizedPotential
import Mathlib.Topology.Compactification.OnePoint.Sphere

noncomputable section
open Polynomial MeasureTheory Real Set Filter Metric
open scoped Topology BoundedContinuousFunction OnePoint
namespace ZeroEvolution

/-- The plane compactified by one point, realized on the metrizable unit sphere. -/
abbrev PoleSphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def poleSphereHomeo : OnePoint ℂ ≃ₜ PoleSphere :=
  onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])

def includePole (b : ℂ) : PoleSphere := poleSphereHomeo (b : OnePoint ℂ)

theorem includePole_openEmbedding : Topology.IsOpenEmbedding includePole :=
  poleSphereHomeo.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

def compactifyPoles (μ : FiniteMeasure ℂ) : FiniteMeasure PoleSphere := μ.map includePole
def finitePoles (σ : FiniteMeasure PoleSphere) : FiniteMeasure ℂ := σ.comap includePole

@[simp] theorem compactifyPoles_mass (μ : FiniteMeasure ℂ) : (compactifyPoles μ).mass = μ.mass := by
  exact μ.map_apply includePole_openEmbedding.continuous.measurable MeasurableSet.univ

theorem finitePoles_mass_le (σ : FiniteMeasure PoleSphere) : (finitePoles σ).mass ≤ σ.mass :=
  FiniteMeasure.mass_comap_le _ _

theorem truncatedLogKernel_at_infinity {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    Tendsto (truncatedLogKernel δ z) (cocompact ℂ) (𝓝 0) := by
  have hn := (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop (max 1 (δ+‖z‖+1))
  have hi : Tendsto (fun b : ℂ => b⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hrat : Tendsto (fun b : ℂ => ‖1-z*b⁻¹‖) (cocompact ℂ) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℂ)) |>.sub (hi.const_mul z)).norm
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  rw [log_one] at hlog
  apply hlog.congr'
  filter_upwards [hn] with b hb
  have hb₁ : 1 ≤ ‖b‖ := (le_max_left ..).trans hb
  have hb₀ : 0 < ‖b‖ := zero_lt_one.trans_le hb₁
  have hdist := norm_sub_norm_le b z
  rw [norm_sub_rev b z] at hdist
  have hfar : δ < ‖z-b‖ := by linarith [le_max_right 1 (δ+‖z‖+1)]
  have hfar' : 0 < ‖z-b‖ := hδ.trans hfar
  have hb' : b ≠ 0 := norm_pos_iff.mp hb₀
  have he : 1-z*b⁻¹ = (b-z)/b := by field_simp
  simp only [Function.comp_apply, truncatedLogKernel, max_eq_right hfar.le, max_eq_right hb₁, he,
    norm_div, norm_sub_rev b z, log_div hfar'.ne' hb₀.ne']

private def sphereTest {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : PoleSphere →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ((OnePoint.continuousMapMk
    ⟨truncatedLogKernel δ z, (continuous_truncatedLogKernel hδ).comp
      (continuous_const.prodMk continuous_id)⟩ 0 (by
      rw [coclosedCompact_eq_cocompact]
      exact truncatedLogKernel_at_infinity hδ z)).comp ⟨poleSphereHomeo.symm, poleSphereHomeo.symm.continuous⟩)

private theorem sphereTest_apply {δ : ℝ} (hδ : 0 < δ) (z b : ℂ) :
    sphereTest hδ z (includePole b) = truncatedLogKernel δ z b := by
  simp [sphereTest, includePole, OnePoint.continuousMapMk]

theorem sphere_truncated_limit {ν : ℕ → FiniteMeasure ℂ} {σ : FiniteMeasure PoleSphere}
    (h : Tendsto (fun n => compactifyPoles (ν n)) atTop (𝓝 σ)) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    Tendsto (fun n => ∫ b, truncatedLogKernel δ z b ∂(ν n : Measure ℂ)) atTop
      (𝓝 (∫ b, truncatedLogKernel δ z b ∂(finitePoles σ : Measure ℂ))) := by
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h (sphereTest hδ z)
  have he (μ : FiniteMeasure ℂ) : (∫ a, sphereTest hδ z a ∂(compactifyPoles μ : Measure PoleSphere)) =
      ∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ) := by
    rw [compactifyPoles, FiniteMeasure.toMeasure_map, includePole_openEmbedding.measurableEmbedding.integral_map]
    simp [sphereTest_apply]
  simp_rw [he] at ht
  convert ht using 2
  let g := sphereTest hδ z
  change (∫ b, truncatedLogKernel δ z b ∂(finitePoles σ : Measure ℂ)) = ∫ b, g b ∂(σ : Measure PoleSphere)
  simp_rw [← sphereTest_apply hδ z]
  rw [finitePoles, FiniteMeasure.toMeasure_comap, ← includePole_openEmbedding.measurableEmbedding.integral_map,
    includePole_openEmbedding.measurableEmbedding.map_comap]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  obtain ⟨a,rfl⟩ := poleSphereHomeo.surjective x
  cases a using OnePoint.rec with
  | infty => simp [sphereTest, OnePoint.continuousMapMk]
  | coe b => exact (hx ⟨b,rfl⟩).elim

/-- Uniformly bounded masses always have a convergent subsequence on the compactified plane.
This statement allows arbitrary escape of mass to its point at infinity. -/
theorem sphere_measure_subsequence {ν : ℕ → FiniteMeasure ℂ} {C : NNReal}
    (hm : ∀ n, (ν n).mass ≤ C) : ∃ σ : FiniteMeasure PoleSphere, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun i => compactifyPoles (ν (φ i))) atTop (𝓝 σ) := by
  letI : Nonempty PoleSphere := ⟨includePole 0⟩
  apply finiteMeasure_subsequence (ν := fun n => compactifyPoles (ν n))
  apply (isCompact_setOf_finiteMeasure_le_of_compactSpace PoleSphere C).closure_of_subset
  rintro _ ⟨n, rfl⟩
  simpa using hm n

end ZeroEvolution
