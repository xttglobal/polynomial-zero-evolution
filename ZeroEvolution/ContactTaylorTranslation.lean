/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactTranslation
import ZeroEvolution.HarmonicMeasure

noncomputable section
open Set Filter Metric MeasureTheory Real
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

private theorem perron_translate (v : ℂ) {Ω : Set ℂ} {f : ℂ →ᵇ ℝ} {u : ℂ → ℝ}
    (hu : PerronMajorant Ω f u) :
    PerronMajorant ((·+v) ⁻¹' Ω) (f.compContinuous ⟨(·+v),by fun_prop⟩) (u ∘ (·+v)) := by
  let e := Homeomorph.addRight v
  obtain ⟨L,hL⟩ := hu.lower
  refine ⟨⟨L,fun _ hz => hL _ hz⟩,hu.lsc.comp e.continuous.continuousOn (fun _ h => h),?_,?_⟩
  · intro p r hr hball
    have himg : closedBall (p+v) r ⊆ Ω := by
      intro z hz
      have H : z-v ∈ closedBall p r := by
        rw [mem_closedBall,dist_eq_norm,show z-v-p=z-(p+v) by abel]
        simpa only [mem_closedBall,dist_eq_norm] using hz
      simpa using hball H
    have h := hu.mean _ _ hr himg
    have he (t : ℝ) : circleMap p r t+v = circleMap (p+v) r t := by unfold circleMap;abel
    simpa only [CircleIntegrable,circleAverage_def,Function.comp_apply,he] using h
  · intro z hz a ha
    have hfront : e z ∈ frontier Ω := by
      change z ∈ frontier (e ⁻¹' Ω) at hz
      rwa [← e.preimage_frontier] at hz
    exact ((e.continuous.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h))).eventually
      (hu.boundary _ hfront a ha)

/-- Translation of the center in a Taylor expansion preserves singularity to
harmonic measure for every bounded domain and every interior pole. -/
theorem singularToHarmonicMeasure_translate {μ : FiniteMeasure ℂ}
    (hs : SingularToHarmonicMeasure (μ:Measure ℂ)) (v : ℂ) :
    SingularToHarmonicMeasure ((translatedMeasure μ v):Measure ℂ) := by
  intro Ω ho hconn hbounded a ha ω hω
  let e := Homeomorph.addRight v
  let D := e ⁻¹' Ω
  let ν := ω.map e.symm.measurable.aemeasurable
  have hν : (ν : Measure ℂ) = (ω : Measure ℂ).map e.symm := rfl
  have hD : Bornology.IsBounded D := by
    obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hbounded
    refine isBounded_iff_forall_norm_le.mpr ⟨M+‖v‖,fun z hz => ?_⟩
    exact (show ‖z‖ ≤ ‖z+v‖+‖v‖ by simpa using norm_sub_le (z+v) v).trans (add_le_add (hM (e z) hz) le_rfl)
  have hP : IsHarmonicMeasure D (e.symm a) ν := by
    constructor
    · rw [hν,e.symm.measurableEmbedding.map_apply,preimage_compl,← e.preimage_frontier,← preimage_comp,
        e.self_comp_symm,preimage_id]
      exact hω.supported
    · intro f
      let g := f.compContinuous ⟨e.symm,e.symm.continuous⟩
      have hint : (∫ z, f z ∂(ν : Measure ℂ)) = ∫ z, g z ∂(ω : Measure ℂ) := by
        rw [hν,e.symm.measurableEmbedding.integral_map]
        rfl
      rw [hint,hω.perron]
      apply le_antisymm
      · apply le_iInf
        intro u
        have h := perron_translate (-v) u.2
        have he : (· + -v) ⁻¹' D = Ω := by ext z;simp [D,e]
        rw [he] at h
        exact iInf_le_of_le ⟨u.val ∘ (· + -v),h⟩ le_rfl
      · apply le_iInf
        intro u
        have h := perron_translate v u.2
        have he : g.compContinuous ⟨(·+v),by fun_prop⟩ = f := by ext z;exact congrArg f (e.symm_apply_apply z)
        rw [he] at h
        exact iInf_le_of_le ⟨u.val ∘ (·+v),h⟩ (EReal.coe_le_coe (congrArg u.val (e.apply_symm_apply a)).le)
  have h := hs D (ho.preimage e.continuous) (e.isConnected_preimage.mpr hconn) hD (e.symm a)
    (by simpa [D]) ν hP
  have hmap := e.measurableEmbedding.mutuallySingular_map h
  rw [hν,Measure.map_map e.measurable e.symm.measurable,e.self_comp_symm,Measure.map_id] at hmap
  exact hmap

end ZeroEvolution
