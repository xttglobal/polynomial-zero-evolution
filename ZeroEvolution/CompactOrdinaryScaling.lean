/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CompactLogFarField

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace ZeroEvolution

theorem compact_ordinary_of_asymptotic {μ : FiniteMeasure ℂ} (hm : μ.mass=1) {R a : ℝ}
    (hs : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) {G : ℂ → ℝ} (hc : Continuous G)
    (he : ∀ᵐ w, normalizedPotential μ w+a=G w)
    (hfar : Tendsto (fun n : ℕ => G (n:ℂ)-log ‖(n:ℂ)‖) atTop (𝓝 0)) :
    ∀ w, ordinaryLogPotential μ w=G w ∧ canonicalPotential μ w ≠ ⊥ := by
  let b := (∫ x, log (max 1 ‖x‖) ∂(μ:Measure ℂ))-a
  have eq (w : ℂ) : ordinaryLogPotential μ w=G w+b ∧ canonicalPotential μ w ≠ ⊥ := by
    obtain ⟨hl,hv⟩ := continuous_potential_representative hc he w
    have hf : canonicalPotential μ w ≠ ⊥ := hv ▸ EReal.coe_ne_bot _
    refine ⟨?_,hf⟩
    rw [ordinaryLogPotential_of_finite μ hs hf,← hl]
    dsimp only [b]
    ring
  have hz : Tendsto (fun n : ℕ => ‖(n:ℂ)‖) atTop atTop := by simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : Tendsto (fun n : ℕ => (ordinaryLogPotential μ (n:ℂ)-log ‖(n:ℂ)‖)-(G (n:ℂ)-log ‖(n:ℂ)‖)) atTop (𝓝 0) := by
    simpa only [sub_zero] using (compact_log_far_field μ hm hs hz).sub hfar
  have hb : b=0 := tendsto_nhds_unique (tendsto_const_nhds (x := b) (f := atTop (α := ℕ))) (by
    apply h.congr
    intro n
    rw [(eq (n:ℂ)).1]
    ring)
  simpa only [hb,add_zero] using eq

theorem ordinaryLogPotential_dilate (μ : FiniteMeasure ℂ) (hm : μ.mass=1) {R : ℝ}
    (hs : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) {c : ℂ} (hc : c ≠ 0) (p : ℂ)
    (hp : canonicalPotential μ p ≠ ⊥) :
    ordinaryLogPotential (μ.map (c*·)) (c*p)=log ‖c‖+ordinaryLogPotential μ p := by
  have hreal : (μ:Measure ℂ).real univ = 1 := by change (μ.mass:ℝ)=1; exact_mod_cast hm
  have hi : Integrable (fun b : ℂ => log ‖p-b‖) (μ:Measure ℂ) :=
    ((finite_potential_value μ p hp).1.add (compact_log_offset_integrable μ hs)).congr
      (.of_forall fun b => sub_add_cancel ..)
  let e := Homeomorph.mulLeft₀ c hc
  unfold ordinaryLogPotential
  rw [FiniteMeasure.toMeasure_map]
  change (∫ b, _ ∂Measure.map e (μ:Measure ℂ)) = _
  rw [e.measurableEmbedding.integral_map]
  change (∫ x, log ‖c*p-c*x‖ ∂(μ:Measure ℂ)) = _
  calc
    _ = ∫ x, log ‖c‖+log ‖p-x‖ ∂(μ:Measure ℂ) := by
      apply integral_congr_ae
      filter_upwards [no_atom_of_finite_potential μ p hp] with x hx
      rw [← mul_sub,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.symm))]
    _ = _ := by rw [integral_add (integrable_const _) hi,integral_const,hreal,one_smul]

end ZeroEvolution
