/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPolarEnergy
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology
namespace ZeroEvolution

private def layer (r s d : ℝ) := log (max r d)-log (max s d)

private theorem layer_antitone {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r) : Antitone (layer r s) := by
  intro x y hxy
  unfold layer
  by_cases hrx : r ≤ x
  · simp [max_eq_right hrx,max_eq_right (hsr.trans hrx),max_eq_right (hrx.trans hxy),
      max_eq_right (hsr.trans (hrx.trans hxy))]
  by_cases hry : r ≤ y
  · rw [max_eq_right hry,max_eq_right (hsr.trans hry),sub_self]
    exact sub_nonneg.mpr (log_le_log (hs.trans_le (le_max_left ..)) (max_le_max_right _ hsr))
  rw [max_eq_left (le_of_not_ge hrx),max_eq_left (le_of_not_ge hry)]
  exact sub_le_sub_left (log_le_log (hs.trans_le (le_max_left ..)) (max_le_max_left _ hxy)) _

private theorem layer_half {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (d : ℝ) :
    layer (r/2) (s/2) d = layer r s (2*d) := by
  unfold layer
  have h (a : ℝ) : max a (2*d) = 2 * max (a/2) d := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1; ring
  rw [h r,h s,log_mul (by norm_num) (lt_max_of_lt_left (half_pos hr)).ne',
    log_mul (by norm_num) (lt_max_of_lt_left (half_pos hs)).ne']
  ring

private theorem layer_integrable (μ : FiniteMeasure ℂ) (z : ℂ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ 1) (hs' : s ≤ 1) :
    Integrable (fun b : ℂ => layer r s ‖z-b‖) (μ : Measure ℂ) := by
  have hi {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) : Integrable (truncatedLogKernel q z) (μ : Measure ℂ) :=
    (integrable_const _).mono'
      (((continuous_truncatedLogKernel hq).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel hq hq' le_rfl))
  apply ((hi hr hr').sub (hi hs hs')).congr (ae_of_all _ fun b => ?_)
  change (log _-log _)-(log _-log _) = layer r s ‖z-b‖
  unfold layer; ring

private theorem integral_layer (μ : FiniteMeasure ℂ) (z : ℂ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ 1) (hs' : s ≤ 1) :
    ∫ b, layer r s ‖z-b‖ ∂μ = regularizedPotential μ r z-regularizedPotential μ s z := by
  have hi {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) : Integrable (truncatedLogKernel q z) (μ : Measure ℂ) :=
    (integrable_const _).mono'
      (((continuous_truncatedLogKernel hq).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel hq hq' le_rfl))
  rw [regularizedPotential,regularizedPotential,← integral_sub (hi hr hr') (hi hs hs')]
  apply integral_congr_ae (ae_of_all _ fun b => ?_)
  unfold layer truncatedLogKernel; ring

/-- A nearest point of a compact carrier bounds all truncation tails at once.
The radius doubles because its distance to every source point is at most
twice the distance from the evaluation point. -/
theorem regularizedPotential_restrict_tail (μ : FiniteMeasure ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) (z : ℂ) :
    ∃ y ∈ K, ∀ n m : ℕ, n ≤ m →
      regularizedPotential (μ.restrict K) (dyadicRadius (n+1)) z -
        regularizedPotential (μ.restrict K) (dyadicRadius (m+1)) z ≤
      regularizedPotential μ (dyadicRadius n) y - regularizedPotential μ (dyadicRadius m) y := by
  obtain ⟨y,hy,hm⟩ := hK.exists_isMinOn hne ((continuous_const.dist continuous_id).continuousOn :
    ContinuousOn (fun b : ℂ => dist z b) K)
  refine ⟨y,hy,fun n m hnm => ?_⟩
  have h1 (j : ℕ) : dyadicRadius j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hhalf (j : ℕ) : dyadicRadius (j+1) = dyadicRadius j / 2 := by simp [dyadicRadius,pow_succ,div_eq_mul_inv]
  rw [← integral_layer _ _ (dyadicRadius_pos _) (dyadicRadius_pos _) (h1 _) (h1 _),
    ← integral_layer _ _ (dyadicRadius_pos _) (dyadicRadius_pos _) (h1 _) (h1 _)]
  have hi := layer_integrable μ y (dyadicRadius_pos n) (dyadicRadius_pos m) (h1 n) (h1 m)
  calc _ ≤ ∫ b in K, layer (dyadicRadius n) (dyadicRadius m) ‖y-b‖ ∂μ := by
          apply integral_mono_ae (layer_integrable (μ.restrict K) z (dyadicRadius_pos _) (dyadicRadius_pos _)
            (h1 _) (h1 _)) hi.integrableOn
          filter_upwards [ae_restrict_mem (μ := (μ : Measure ℂ)) hK.measurableSet] with b hb
          rw [hhalf,hhalf,layer_half (dyadicRadius_pos _) (dyadicRadius_pos _)]
          apply layer_antitone (dyadicRadius_pos _) (dyadicRadius_antitone hnm)
          rw [← dist_eq_norm,← dist_eq_norm]
          have hnear : dist z y ≤ dist z b := hm hb
          linarith [dist_triangle y z b,dist_comm y z]
       _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun b =>
         sub_nonneg.mpr (log_le_log ((dyadicRadius_pos m).trans_le (le_max_left ..))
           (max_le_max_right _ (dyadicRadius_antitone hnm))))

private theorem dyadic_jensen_limit (μ : FiniteMeasure ℂ) (z : ℂ) :
    Tendsto (fun n => (regularizedPotential μ (dyadicRadius n) z:EReal)) atTop (𝓝 (canonicalPotential μ z)) := by
  apply tendsto_atTop_iInf
  intro n m hnm
  exact EReal.coe_le_coe_iff.mpr (regularizedPotential_mono μ (dyadicRadius_pos m) (dyadicRadius_antitone hnm)
    (pow_le_one₀ (by norm_num) (by norm_num)) z)

/-- Uniform convergence on a compact carrier gives a finite continuous
potential on the entire plane after restriction to that carrier. -/
theorem continuousPotential_restrict {μ : FiniteMeasure ℂ} {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {f : ℂ → ℝ} (h : TendstoUniformlyOn (fun n => regularizedPotential μ (dyadicRadius n)) f atTop K) :
    ∃ U : ℂ → ℝ, Continuous U ∧ ∀ z, canonicalPotential (μ.restrict K) z = (U z : EReal) := by
  let ν := μ.restrict K
  let G (n : ℕ) := regularizedPotential ν (dyadicRadius n)
  have h1 (j : ℕ) : dyadicRadius j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hMono (z : ℂ) : Antitone (fun n => G n z) :=
    fun n m he => regularizedPotential_mono ν (dyadicRadius_pos m) (dyadicRadius_antitone he) (h1 n) z
  have hc : UniformCauchySeqOn G atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp h.uniformCauchySeqOn ε hε
    have htail (n m : ℕ) (hn : N ≤ n) (hm : n ≤ m) (z : ℂ) : dist (G (n+1) z) (G (m+1) z) < ε := by
      obtain ⟨y,hy,hb⟩ := regularizedPotential_restrict_tail μ hK hne z
      have hy' := hN n hn m (hn.trans hm) y hy
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hMono z (by omega : n+1 ≤ m+1)))]
      exact (hb n m hm).trans_lt ((le_abs_self _).trans_lt hy')
    refine ⟨N+1,fun m hm n hn z _ => ?_⟩
    rcases m with _|m <;> first | omega | skip
    rcases n with _|n <;> first | omega | skip
    rcases le_total m n with he|he
    · exact htail m n (by omega) he z
    · rw [dist_comm]; exact htail n m (by omega) he z
  have hc' (z : ℂ) : CauchySeq (fun n => G n z) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc ε he
    exact ⟨N,fun m hm n hn => hN m hm n hn z (mem_univ _)⟩
  choose U hU using fun z => cauchySeq_tendsto_of_complete (hc' z)
  have hu := tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto fun z _ => hU z)
  refine ⟨U,hu.continuous (Frequently.of_forall fun n => regularizedPotential_continuous ν
    (dyadicRadius_pos n) (h1 n)),?_⟩
  intro z
  exact tendsto_nhds_unique (dyadic_jensen_limit ν z) ((continuous_coe_real_ereal.tendsto _).comp (hU z))

/-- A positive-measure nonpolar piece of a finite charge contains a positive
compact subcharge with finite continuous potential on the entire plane.
Egorov's theorem is applied only on the finite-value set. -/
theorem exists_compact_continuous_subcharge {μ : FiniteMeasure ℂ} {S : Set ℂ} (hS : MeasurableSet S)
    (hpos : 0 < (μ : Measure ℂ) S) (hfinite : ∀ z ∈ S, canonicalPotential μ z ≠ ⊥) :
    ∃ K ⊆ S, IsCompact K ∧ 0 < (μ : Measure ℂ) K ∧
      ∃ U : ℂ → ℝ, Continuous U ∧ ∀ z, canonicalPotential (μ.restrict K) z = (U z : EReal) := by
  let F (n : ℕ) := regularizedPotential μ (dyadicRadius n)
  let U (z : ℂ) := (canonicalPotential μ z).toReal
  have hF (n : ℕ) : Continuous (F n) := regularizedPotential_continuous μ (dyadicRadius_pos n)
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hU : Measurable U := measurable_ereal_toReal.comp (canonicalPotential_upperSemicontinuous μ).measurable
  have hh : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S → Tendsto (fun n => F n z) atTop (𝓝 (U z)) := by
    apply ae_of_all
    intro z hz
    simpa [Function.comp_def,F,U] using
      (EReal.tendsto_toReal (canonicalPotential_ne_top μ z) (hfinite z hz)).comp (dyadic_jensen_limit μ z)
  let e := ((μ : Measure ℂ) S).toReal/2
  have hf : 0 < ((μ : Measure ℂ) S).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have he : 0 < e := half_pos hf
  obtain ⟨B,hBS,hB,hsmall,hunif⟩ := tendstoUniformlyOn_of_ae_tendsto (fun n => (hF n).stronglyMeasurable)
    hU.stronglyMeasurable hS (measure_ne_top _ _) hh he
  have hB' : (μ : Measure ℂ) B < (μ : Measure ℂ) S := by
    apply hsmall.trans_lt
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure ℂ) S)]
    exact (ENNReal.ofReal_lt_ofReal_iff hf).mpr (half_lt_self hf)
  have hrem : 0 < (μ : Measure ℂ) (S \ B) := by
    rw [measure_sdiff hBS hB.nullMeasurableSet (measure_ne_top _ _)]
    exact tsub_pos_of_lt hB'
  obtain ⟨K,hKB,hK,hKpos⟩ := (hS.diff hB).exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hrem
  exact ⟨K,hKB.trans sdiff_subset,hK,hKpos,continuousPotential_restrict hK
    (nonempty_of_measure_ne_zero hKpos.ne') (hunif.mono hKB)⟩

end ZeroEvolution
