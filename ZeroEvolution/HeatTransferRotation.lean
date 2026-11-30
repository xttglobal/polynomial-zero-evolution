/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HarmonicMeasure
import ZeroEvolution.CircleRotation

noncomputable section
open Filter Set Metric MeasureTheory Complex Real
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

private theorem rotate_circle_mean {c : ℂ} (hc : ‖c‖=1) (u : ℂ → ℝ) (p : ℂ) (r : ℝ)
    (hi : CircleIntegrable u (c*p) r) :
    CircleIntegrable (fun z => u (c*z)) p r ∧ circleAverage (fun z => u (c*z)) p r = circleAverage u (c*p) r := by
  let f (t : ℝ) := u (circleMap (c*p) r t)
  have hf : Function.Periodic f (2*Real.pi) := (periodic_circleMap _ _).comp u
  have he : Complex.exp ((c.arg:ℂ)*I) = c := by simpa [hc] using Complex.norm_mul_exp_arg_mul_I c
  have hcircle (t : ℝ) : c*circleMap p r t = circleMap (c*p) r (t+c.arg) := by
    unfold circleMap
    rw [Complex.ofReal_add,add_mul,Complex.exp_add,he]
    ring
  constructor
  · unfold CircleIntegrable
    simp_rw [hcircle]
    change IntervalIntegrable (fun t => f (t+c.arg)) volume 0 (2*Real.pi)
    rw [IntervalIntegrable.comp_add_right_iff]
    exact hf.intervalIntegrable₀ Real.two_pi_pos.ne' hi _ _
  · rw [circleAverage_def,circleAverage_def]
    simp_rw [hcircle]
    change _ • (∫ t in (0:ℝ)..2*Real.pi, f (t+c.arg)) = _
    rw [intervalIntegral.integral_comp_add_right]
    congr 1
    simpa [f,add_comm] using hf.intervalIntegral_add_eq c.arg 0

private theorem perron_pull {c : ℂ} (hc : ‖c‖=1) {Ω : Set ℂ} {f : ℂ →ᵇ ℝ} {u : ℂ → ℝ}
    (hu : PerronMajorant Ω f u) : PerronMajorant ((c*·) ⁻¹' Ω)
      (f.compContinuous ⟨(c*·),by fun_prop⟩) (u ∘ (c*·)) := by
  have hn : c ≠ 0 := by intro he;simp [he] at hc
  let e := Homeomorph.mulLeft₀ c hn
  obtain ⟨L,hL⟩ := hu.lower
  refine ⟨⟨L,fun _ hz => hL _ hz⟩,hu.lsc.comp e.continuous.continuousOn (fun _ h => h),?_,?_⟩
  · intro p r hr hball
    have himg : closedBall (c*p) r ⊆ Ω := by
      intro z hz
      have H : c⁻¹*z ∈ closedBall p r := by
        rw [mem_closedBall,dist_eq_norm,show c⁻¹*z-p=c⁻¹*(z-c*p) by field_simp,norm_mul,norm_inv,hc,inv_one,one_mul]
        simpa only [mem_closedBall,dist_eq_norm] using hz
      simpa only [mem_preimage,← mul_assoc,mul_inv_cancel₀ hn,one_mul] using hball H
    have h := hu.mean _ _ hr himg
    have ht := rotate_circle_mean hc u p r h.1
    exact ⟨ht.1,ht.2.le.trans h.2⟩
  · intro z hz a ha
    have hfront : e z ∈ frontier Ω := by
      change z ∈ frontier (e ⁻¹' Ω) at hz
      rwa [← e.preimage_frontier] at hz
    exact ((e.continuous.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h))).eventually (hu.boundary _ hfront a ha)

theorem singularToHarmonicMeasure_rotate {μ : FiniteMeasure ℂ} (hμ : SingularToHarmonicMeasure (μ : Measure ℂ))
    {c : ℂ} (hc : ‖c‖=1) : SingularToHarmonicMeasure ((μ.map (c*·) : FiniteMeasure ℂ) : Measure ℂ) := by
  intro Ω ho hconn hbounded a ha ω hω
  have hn : c ≠ 0 := by intro he;simp [he] at hc
  let e := Homeomorph.mulLeft₀ c hn
  let D := e ⁻¹' Ω
  let ν := ω.map e.symm.measurable.aemeasurable
  have hν : (ν : Measure ℂ) = (ω : Measure ℂ).map e.symm := rfl
  have hD : Bornology.IsBounded D := by
    obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hbounded
    exact isBounded_iff_forall_norm_le.mpr ⟨C,fun z hz => by simpa [e,norm_mul,hc] using hC (e z) hz⟩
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
        have h := perron_pull (c := c⁻¹) (by simp [hc]) u.2
        have hDom : (c⁻¹*·) ⁻¹' D = Ω := by ext z;simp [D,e,← mul_assoc,hn]
        rw [hDom] at h
        exact iInf_le_of_le ⟨u.val ∘ (c⁻¹*·),h⟩ le_rfl
      · apply le_iInf
        intro u
        have h := perron_pull hc u.2
        have hfg : g.compContinuous ⟨(c*·),by fun_prop⟩ = f := by ext z;exact congrArg f (e.symm_apply_apply z)
        rw [hfg] at h
        apply iInf_le_of_le ⟨u.val ∘ (c*·),h⟩
        exact EReal.coe_le_coe_iff.mpr (congrArg u.val (e.apply_symm_apply a)).le
  have h := hμ D (ho.preimage e.continuous) (e.isConnected_preimage.mpr hconn) hD (e.symm a)
    (by simpa [D]) ν hP
  have hmap := e.measurableEmbedding.mutuallySingular_map h
  rw [hν,Measure.map_map e.measurable e.symm.measurable,e.self_comp_symm,Measure.map_id] at hmap
  exact hmap

end ZeroEvolution
