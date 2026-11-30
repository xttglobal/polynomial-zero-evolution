/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPerronEnvelope
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
open Filter Set Metric Real MeasureTheory InnerProductSpace
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

private theorem modification_boundary {Ω : Set ℂ} (ho : IsOpen Ω) {f : ℂ → ℝ}
    (u : PerronModification Ω f) {z : ℂ} (hz : z ∈ frontier Ω) : u.value z = f z := by
  obtain ⟨K,_,hK,he⟩ := u.compact_change
  exact he (fun hk => (ho.frontier_eq ▸ hz).2 (hK hk))

private theorem modification_lower {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (f : ℂ →ᵇ ℝ) (u : PerronModification Ω f) (z : ℂ) : -‖f‖ ≤ u.value z := by
  by_cases hz : z ∈ Ω
  · let g (x : ℂ) := u.value x+‖f‖
    have hc : Continuous g := u.continuous.add continuous_const
    have hn : 0 ≤ g z := by
      apply local_supermean_nonneg ho hb hc.continuousOn.lowerSemicontinuousOn _ _ hz
      · intro x hx d hd
        have h0 : 0 ≤ g x := by dsimp [g]; rw [modification_boundary ho u hx]; linarith [f.neg_norm_le_apply x]
        exact (hc.continuousWithinAt.eventually (lt_mem_nhds (hd.trans_le h0))).mono fun _ h => h.le
      · intro x hx
        obtain ⟨r,hr,hB⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
        refine ⟨r,hr,hB,hc.continuousOn.circleIntegrable hr.le,?_⟩
        rw [show circleAverage g x r = circleAverage u.value x r+‖f‖ by
          dsimp only [g]
          rw [circleAverage_fun_add (u.continuous.continuousOn.circleIntegrable hr.le) (circleIntegrable_const _ _ _),
            circleAverage_const]]
        exact add_le_add_left (u.supermean x r hr hB) _
    dsimp [g] at hn; linarith
  · obtain ⟨K,_,hK,he⟩ := u.compact_change
    rw [he (show z ∉ K from fun hk => hz (hK hk))]
    exact f.neg_norm_le_apply _

private theorem modification_majorant {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (f : ℂ →ᵇ ℝ) (u : PerronModification Ω f) : PerronMajorant Ω f u.value := by
  refine ⟨⟨-‖f‖,fun x _ => modification_lower ho hb f u x⟩,u.continuous.continuousOn.lowerSemicontinuousOn,
    fun c r hr hB => ⟨u.continuous.continuousOn.circleIntegrable hr.le,u.supermean c r hr hB⟩,?_⟩
  intro x hx d hd
  rw [← modification_boundary ho u hx] at hd
  exact (u.continuous.continuousWithinAt.eventually (lt_mem_nhds hd)).mono fun _ h => h.le

private abbrev ang := (volume : Measure ℝ).restrict (Ioc 0 (2*π))

private theorem circle_limit_bounded {v : ℕ → ℂ → ℝ} {H : ℂ → ℝ} (hv : ∀ n, Continuous (v n))
    (h : ∀ z, Tendsto (fun n => v n z) atTop (𝓝 (H z))) {M : ℝ} (hb : ∀ n z, ‖v n z‖ ≤ M) (c : ℂ) (r : ℝ) :
    Tendsto (fun n => circleAverage (v n) c r) atTop (𝓝 (circleAverage H c r)) := by
  have hi : Tendsto (fun n => ∫ θ, v n (circleMap c r θ) ∂ang) atTop
      (𝓝 (∫ θ, H (circleMap c r θ) ∂ang)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => ((hv n).comp (continuous_circleMap ..)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun θ => hb n _) (ae_of_all _ fun θ => h _)
  simpa only [circleAverage,intervalIntegral.integral_of_le two_pi_pos.le,smul_eq_mul] using hi.const_mul ((2*π)⁻¹)

private theorem circle_integrable_of_bounded {H : ℂ → ℝ} (hH : Measurable H) {M : ℝ} (hb : ∀ z, ‖H z‖ ≤ M)
    (c : ℂ) (r : ℝ) : CircleIntegrable H c r := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mpr
  apply (integrable_const (μ := ang) M).mono' (hH.comp (continuous_circleMap ..).measurable).aestronglyMeasurable
  exact ae_of_all _ fun _ => hb _

/-- A bounded continuous supermean datum is Perron resolutive. The increasing
lower class already contains the negative of the envelope, and upper Perron
functions converge down to its value simultaneously at all poles. -/
theorem supermean_perron_approximation {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (f : ℂ →ᵇ ℝ) (hf : SupermeanOn (f : ℂ → ℝ) Ω) :
    ∃ (H : ℂ → ℝ) (v : ℕ → ℂ → ℝ), PerronMajorant Ω (-f) (-H) ∧
      (∀ n, PerronMajorant Ω f (v n)) ∧ (∀ z, Tendsto (fun n => v n z) atTop (𝓝 (H z))) ∧
      Measurable H ∧ (∀ z, ‖H z‖ ≤ ‖f‖) ∧ ∀ c r, 0 < r → closedBall c r ⊆ Ω → circleAverage H c r = H c := by
  let I := PerronModification Ω (f : ℂ → ℝ)
  letI : Nonempty I := ⟨⟨f,f.continuous,hf,le_rfl,⟨∅,isCompact_empty,empty_subset _,fun _ _ => rfl⟩⟩⟩
  let H (z : ℂ) := ⨅ u : I, u.value z
  have hbound (z : ℂ) : BddBelow (range fun u : I => u.value z) :=
    ⟨-‖f‖,fun _ ⟨u,he⟩ => he ▸ modification_lower ho hb f u z⟩
  have hH : UpperSemicontinuous H := upperSemicontinuous_ciInf hbound fun i => i.continuous.upperSemicontinuous
  have hle (u : I) (z : ℂ) : H z ≤ u.value z := ciInf_le (hbound z) u
  have hlo (z : ℂ) : -‖f‖ ≤ H z := le_ciInf fun u : I => modification_lower ho hb f u z
  have hhi (z : ℂ) : H z ≤ f z := (hle (Classical.choice (inferInstance : Nonempty I)) z).trans
    ((Classical.choice (inferInstance : Nonempty I)).le_data z)
  have hnorm (z : ℂ) : ‖H z‖ ≤ ‖f‖ := by rw [Real.norm_eq_abs,abs_le]; exact ⟨hlo z,(hhi z).trans (f.apply_le_norm z)⟩
  obtain ⟨v,_,hconv⟩ := continuous_envelope_decreasing_sequence (fun u : I => u.value)
    (fun u => u.continuous) PerronModification.exists_min hbound
  have hmean (c : ℂ) (r : ℝ) (hr : 0 < r) (hB : closedBall c r ⊆ Ω) : circleAverage H c r = H c := by
    obtain ⟨δ,hδ,hwide⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open ho hB
    rw [cthickening_closedBall hδ.le hr.le] at hwide
    choose q hq hqm using fun n => (v n).exists_lift ho (add_pos hδ hr) hwide
    have hqconv (z : ℂ) : Tendsto (fun n => (q n).value z) atTop (𝓝 (H z)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv z) (fun n => hle (q n) z) (fun n => hq n z)
    have ht := circle_limit_bounded (fun n => (q n).continuous) hqconv (M := ‖f‖) (fun n z => by
      rw [Real.norm_eq_abs,abs_le]; exact ⟨modification_lower ho hb f (q n) z,((q n).le_data z).trans (f.apply_le_norm z)⟩) c r
    have he n := hqm n c r hr (closedBall_subset_ball (lt_add_of_pos_left _ hδ))
    simp_rw [he] at ht
    exact tendsto_nhds_unique ht (hqconv c)
  refine ⟨H,fun n => (v n).value,?_,fun n => modification_majorant ho hb f (v n),hconv,hH.measurable,hnorm,hmean⟩
  refine ⟨⟨-‖f‖,fun z _ => neg_le_neg ((hhi z).trans (f.apply_le_norm z))⟩,?_,?_,?_⟩
  · intro x _ d hd
    change d < -H x at hd
    exact (((hH x) (-d) (by linarith)).filter_mono nhdsWithin_le_nhds).mono fun y hy => by
      change d < -H y; linarith
  · intro c r hr hB
    have hi := circle_integrable_of_bounded hH.measurable hnorm c r
    refine ⟨hi.neg,?_⟩
    change circleAverage (-H) c r ≤ -(H c)
    rw [show -H = (-1:ℝ) • H by simp,circleAverage_smul,hmean c r hr hB]
    simp
  · intro x _ d hd
    change d < -f x at hd
    have hnear := (f.continuous.neg.continuousWithinAt (s := Ω)).eventually (lt_mem_nhds hd)
    exact hnear.mono fun z hz => hz.le.trans (neg_le_neg (hhi z))

end ZeroEvolution
