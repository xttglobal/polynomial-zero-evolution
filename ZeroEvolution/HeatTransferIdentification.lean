/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferLaplaceContour
import ZeroEvolution.OutputIdentification

noncomputable section
open Filter Set MeasureTheory Polynomial Real Metric
open scoped Topology
namespace ZeroEvolution

/-- The Gaussian contour upper bound for every subsequential heat potential. -/
theorem Prepares.heat_profile_upper {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    {h : ℝ} (hh : 0 < h) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) {η : FiniteMeasure ℂ} {c : ℝ}
    (hw : Tendsto (fun n => zeroMeasure (d n) (heat (d n) (-h) (P (d n)))) atTop (𝓝 η))
    (hc : Tendsto (fun n => logOffset (d n) (P (d n)) (heat (d n) (-h) (P (d n)))) atTop (𝓝 c))
    (w : ℂ) : canonicalPotential η w+c ≤ heatBarrier μ w h := by
  by_contra! H
  obtain ⟨s,hs,hV⟩ := EReal.exists_between_coe_real H
  obtain ⟨γ,hγ⟩ := iInf_lt_iff.mp hs
  obtain ⟨r,hr,hR⟩ := hp.heat_contour_rate hh γ w hγ
  apply hV.not_ge
  apply canonical_le_rate_from_disk_limits (fun n => (hp.1 (d n)).1) hd _ ⟨r,hr,hd.eventually hR⟩
  intro r hr
  exact diskModulus_tendsto_weak (fun n => (hp.1 (d n)).1) (fun n => heat_ne_zero _ (hp.1 (d n)).1 _)
    (fun n => by rw [heat_natDegree_preserved,(hp.1 (d n)).2]) hw hc w hr

private theorem Prepares.heat_offset_bounds {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (τ : ℂ) : ∃ K : ℝ, ∀ᶠ n in atTop, logOffset n (P n) (heat n τ (P n)) ∈ Icc (-K) K := by
  let b := max 1 (sqrt ‖τ‖)
  have hb : 0 < b := lt_max_of_lt_left zero_lt_one
  have ht : ‖τ‖ ≤ b^2 := by
    calc ‖τ‖ = (sqrt ‖τ‖)^2 := (sq_sqrt (norm_nonneg _)).symm
         _ ≤ b^2 := by gcongr; exact le_max_right ..
  refine ⟨2*log 2+log (1+b),?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact abs_le.mp (heat_logOffset_abs_le hn (hp.1 n).1 (hp.1 n).2.le τ hb ht)

/-- Weak compactness and uniqueness up to an additive scalar identify the
full sequence from its canonical subsequential profiles. -/
theorem Prepares.heat_law_from_cluster_profiles {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (τ : ℂ) (V : ℂ → EReal)
    (H : ∀ (d : ℕ → ℕ), Tendsto d atTop atTop → ∀ (η : FiniteMeasure ℂ) (c : ℝ),
      Tendsto (fun n => zeroMeasure (d n) (heat (d n) τ (P (d n)))) atTop (𝓝 η) →
      Tendsto (fun n => logOffset (d n) (P (d n)) (heat (d n) τ (P (d n)))) atTop (𝓝 c) →
      ∀ᵐ w : ℂ, canonicalPotential η w+c = V w) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ), η.mass=1 ∧
      Tendsto (fun n => zeroMeasure n (heat n τ (P n))) atTop (𝓝 η) ∧
      ∀ᵐ w : ℂ, canonicalPotential η w+c = V w := by
  let ν (n : ℕ) := zeroMeasure n (heat n τ (P n))
  obtain ⟨K,hK⟩ := hp.heat_offset_bounds τ
  have ident {η : FiniteMeasure ℂ} {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
      (hw : Tendsto (ν ∘ d) atTop (𝓝 η)) : ∃ c : ℝ, ∀ᵐ w : ℂ, canonicalPotential η w+c = V w := by
    obtain ⟨c,_,f,hf,hc⟩ := isCompact_Icc.tendsto_subseq' (hd.eventually hK).frequently
    exact ⟨c,H (d ∘ f) (hd.comp hf.tendsto_atTop) η c (hw.comp hf.tendsto_atTop) hc⟩
  obtain ⟨η,d,hd,hm,hw⟩ := hp.heat_subsequence τ
  obtain ⟨a,ha⟩ := ident hd.tendsto_atTop hw
  refine ⟨η,a,hm,?_,ha⟩
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨η',_,hη'⟩ := (hp.heat_compact_closure τ).exists_mapClusterPt_of_frequently (l := (atTop : Filter ℕ))
    (Frequently.of_forall fun i => subset_closure (mem_range_self (f := ν) (f i)))
  obtain ⟨g,hg,hg'⟩ := finiteMeasure_sequence_of_cluster hη'
  obtain ⟨a',ha'⟩ := ident (hf.comp hg.tendsto_atTop) hg'
  have he : η' = η := by
    apply finiteMeasure_eq_of_normalizedPotential_ae_eq_add η' η (a-a')
    filter_upwards [ha',ha,canonicalPotential_ae η',canonicalPotential_ae η] with w h₁ h₂ h₃ h₄
    have hh := h₁.trans h₂.symm
    rw [h₃,h₄,← EReal.coe_add,← EReal.coe_add,EReal.coe_eq_coe_iff] at hh
    linarith
  exact ⟨g,he ▸ hg'⟩

theorem Prepares.heat_log_from_cluster_profiles {P : ℕ → ℂ[X]} {μ η : FiniteMeasure ℂ} (hp : Prepares P μ)
    (τ : ℂ) (V : ℂ → EReal) {c : ℝ}
    (hw : Tendsto (fun n => zeroMeasure n (heat n τ (P n))) atTop (𝓝 η))
    (he : ∀ᵐ z : ℂ, canonicalPotential η z+c=V z)
    (H : ∀ (d : ℕ → ℕ), Tendsto d atTop atTop → ∀ b : ℝ,
      Tendsto (fun i => logOffset (d i) (P (d i)) (heat (d i) τ (P (d i)))) atTop (𝓝 b) →
      ∀ᵐ z : ℂ, canonicalPotential η z+b=V z) :
    ∀ R ≥ 0, Tendsto (fun n => ∫ z in closedBall (0:ℂ) R,
      |inputNormalizedLog n (P n) (heat n τ (P n)) z - (V z).toReal|) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hp.heat_offset_bounds τ
  have hc : Tendsto (fun n => logOffset n (P n) (heat n τ (P n))) atTop (𝓝 c) := by
    apply tendsto_of_subseq_tendsto
    intro f hf
    obtain ⟨b,_,g,hg,hb⟩ := isCompact_Icc.tendsto_subseq' (hf.eventually hK).frequently
    have he' := H (f ∘ g) (hf.comp hg.tendsto_atTop) b hb
    have heq : ∀ᵐ z : ℂ, normalizedPotential η z+b=normalizedPotential η z+c := by
      filter_upwards [he',he,canonicalPotential_ae η] with z h₁ h₂ h₃
      simpa only [h₃,← EReal.coe_add,EReal.coe_eq_coe_iff] using h₁.trans h₂.symm
    obtain ⟨z,hz⟩ := heq.exists
    exact ⟨g,add_left_cancel hz ▸ hb⟩
  intro R hR
  have hl := inputNormalizedLog_local_L1 (fun n => heat_ne_zero n (hp.1 n).1 τ) hw hc hR
  apply hl.congr'
  filter_upwards with n
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae (canonicalPotential_ae η)] with z hz hz'
  rw [← hz,hz',← EReal.coe_add,EReal.toReal_coe]

end ZeroEvolution
