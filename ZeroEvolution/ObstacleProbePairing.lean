/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactSweepData
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology BoundedContinuousFunction ZeroAtInfty
namespace ZeroEvolution

theorem IsObstacleProbe.finite {K : Set ℂ} {η : FiniteMeasure ℂ} (h : IsObstacleProbe K η) (w : ℂ) :
    canonicalPotential η w ≠ ⊥ := by
  obtain ⟨U,_,he⟩ := h.continuous_potential
  rw [he]
  exact EReal.coe_ne_bot _

private theorem probe_bounds {K : Set ℂ} (hK : IsCompact K) {η : FiniteMeasure ℂ} (h : IsObstacleProbe K η) :
    ∃ R : ℝ, (∀ᵐ w ∂(η:Measure ℂ), ‖w‖ ≤ R) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  exact ⟨R,h.supported.mono fun w hw => hR w hw⟩

/-- Subtracting the far-field logarithm makes a compact obstacle probe a
bounded continuous test against every finite source, without a log moment. -/
def centeredProbe {K : Set ℂ} (hK : IsCompact K) {η : FiniteMeasure ℂ} (h : IsObstacleProbe K η) : ℂ →ᵇ ℝ :=
  (show C₀(ℂ,ℝ) from
    { toFun := fun w => ordinaryLogPotential η w-log (max 1 ‖w‖)
      continuous_toFun := by
        obtain ⟨R,hR⟩ := probe_bounds hK h
        obtain ⟨U,hU,he⟩ := h.continuous_potential
        have eq (w : ℂ) : normalizedPotential η w = U w :=
          EReal.coe_eq_coe_iff.mp (((finite_potential_value η w (h.finite w)).2).symm.trans (he w))
        let c := ∫ b, log (max 1 ‖b‖) ∂(η:Measure ℂ)
        have hcont : Continuous (fun w : ℂ => U w+c-log (max 1 ‖w‖)) :=
          (hU.add continuous_const).sub ((continuous_const.max continuous_norm).log
            fun _ => (lt_max_of_lt_left zero_lt_one).ne')
        exact hcont.congr fun w => by rw [ordinaryLogPotential_of_finite η hR (h.finite w),eq]
      zero_at_infty' := by
        have hz := tendsto_norm_cocompact_atTop (E := ℂ)
        obtain ⟨R,hR⟩ := probe_bounds hK h
        apply (compact_log_far_field η h.mass hR (z := id) hz).congr'
        filter_upwards [hz.eventually_ge_atTop 1] with w hw
        simp [max_eq_right hw] }).toBCF

/-- Against a compact continuous-potential probe one may transpose the
normalized log kernel with an arbitrary finite planar source. -/
theorem obstacle_probe_pairing {K : Set ℂ} (hK : IsCompact K) {η : FiniteMeasure ℂ}
    (hη : IsObstacleProbe K η) (source : FiniteMeasure ℂ) :
    Integrable (normalizedPotential source) (η:Measure ℂ) ∧
    (∫ w, normalizedPotential source w ∂(η:Measure ℂ)) = ∫ b, centeredProbe hK hη b ∂(source:Measure ℂ) := by
  obtain ⟨R,hR⟩ := probe_bounds hK hη
  let K₀ (b w : ℂ) := log ‖b-w‖-log (max 1 ‖b‖)
  let f := centeredProbe hK hη
  have hm : (η:Measure ℂ).real univ=1 := by change (η.mass:ℝ)=1; exact_mod_cast hη.mass
  have hlog (b : ℂ) : Integrable (fun w : ℂ => log ‖b-w‖) (η:Measure ℂ) :=
    ((finite_potential_value η b (hη.finite b)).1.add (compact_log_offset_integrable η hR)).congr (.of_forall fun _ => sub_add_cancel ..)
  have hk (b : ℂ) : Integrable (K₀ b) (η:Measure ℂ) := (hlog b).sub (integrable_const _)
  have hv (b : ℂ) : (∫ w, K₀ b w ∂(η:Measure ℂ)) = f b := by
    dsimp only [K₀]
    rw [integral_sub (hlog b) (integrable_const _),integral_const,hm,one_smul]
    rfl
  let C := log (1+max 0 R)
  have hC : 0 ≤ C := log_nonneg (by linarith [le_max_left (0:ℝ) R])
  have hupper (b : ℂ) : ∀ᵐ w ∂(η:Measure ℂ), K₀ b w ≤ C := by
    filter_upwards [hR,no_atom_of_finite_potential η b (hη.finite b)] with w hw hne
    have hdist := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hup := norm_truncatedLogKernel (δ := 1) zero_lt_one le_rfl (hw.trans (le_max_right 0 R)) b
    calc
      K₀ b w ≤ truncatedLogKernel 1 w b := by
        dsimp only [K₀,truncatedLogKernel]
        rw [norm_sub_rev b w]
        exact sub_le_sub_right (log_le_log hdist (le_max_right ..)) _
      _ ≤ _ := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,div_one] using hup)
  have hmeas : Measurable (Function.uncurry K₀) :=
    (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).sub
      (Real.measurable_log.comp (measurable_const.max measurable_fst.norm))
  have hI : Integrable (Function.uncurry K₀) ((source:Measure ℂ).prod (η:Measure ℂ)) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    refine ⟨.of_forall hk,?_⟩
    apply (integrable_const (2*C+‖f‖)).mono' hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro b
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hbd : ∀ᵐ w ∂(η:Measure ℂ), ‖K₀ b w‖ ≤ 2*C-K₀ b w := (hupper b).mono fun w hw => by
      rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith
    have hint := integral_mono_ae (hk b).norm ((integrable_const (2*C)).sub (hk b)) hbd
    simp only [Pi.sub_apply] at hint
    rw [integral_sub (integrable_const _) (hk b),integral_const,hm,one_smul,hv] at hint
    change (∫ w, ‖K₀ b w‖ ∂(η:Measure ℂ)) ≤ 2*C+‖f‖
    linarith [f.neg_norm_le_apply b]
  have hs (w : ℂ) : (∫ b, K₀ b w ∂(source:Measure ℂ)) = normalizedPotential source w := by
    unfold normalizedPotential
    apply integral_congr_ae
    exact .of_forall fun b => by simp only [K₀,norm_sub_rev b w]
  refine ⟨hI.integral_prod_right.congr (.of_forall hs),?_⟩
  exact (integral_congr_ae (.of_forall fun w => (hs w).symm)).trans
    ((integral_integral_swap hI).symm.trans (integral_congr_ae (.of_forall hv)))

theorem IsCompactObstacleSweep.probe_difference {K : Set ℂ} (hK : IsCompact K) {input source τ η ξ : FiniteMeasure ℂ}
    (h : IsCompactObstacleSweep K input source τ) (hη : IsObstacleProbe K η) (hξ : IsObstacleProbe K ξ) :
    (∫ w, normalizedPotential τ w-normalizedPotential source w ∂(η:Measure ℂ)) =
      ∫ w, normalizedPotential τ w-normalizedPotential source w ∂(ξ:Measure ℂ) := by
  let f := centeredProbe hK hη
  let g := centeredProbe hK hξ
  have he (w : ℂ) : ordinaryLogPotential η w-ordinaryLogPotential ξ w = f w-g w := by
    change _ = (_-log (max 1 ‖w‖))-(_-log (max 1 ‖w‖))
    ring
  have hm := h.moments η ξ hη hξ
  simp only [he,integral_sub (f.integrable _) (g.integrable _)] at hm
  obtain ⟨i₁,e₁⟩ := obstacle_probe_pairing hK hη τ
  obtain ⟨i₂,e₂⟩ := obstacle_probe_pairing hK hη source
  obtain ⟨i₃,e₃⟩ := obstacle_probe_pairing hK hξ τ
  obtain ⟨i₄,e₄⟩ := obstacle_probe_pairing hK hξ source
  rw [integral_sub i₁ i₂,integral_sub i₃ i₄,e₁,e₂,e₃,e₄]
  change (∫ w,f w ∂(τ:Measure ℂ))-_ = (∫ w,g w ∂(τ:Measure ℂ))-
    ∫ w,g w ∂(source:Measure ℂ)
  linarith

end ZeroEvolution
