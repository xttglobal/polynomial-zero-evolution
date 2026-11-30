/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactObstacleMoments
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

noncomputable section
open Classical MeasureTheory Filter Metric Set Real ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace ZeroEvolution

/-- Full-plane balayage of any finite charge onto a nonpolar compact
obstacle carrying a continuous-potential probe. Its exterior part is obtained
from countably many ordinary harmonic measures of bounded domains. -/
theorem exists_compact_obstacle_sweep {K : Set ℂ} (hK : IsCompact K) {η : FiniteMeasure ℂ}
    (hη : IsObstacleProbe K η) {input : FiniteMeasure ℂ} (hinput : SingularToHarmonicMeasure (input:Measure ℂ))
    (src : FiniteMeasure ℂ) : ∃ τ, IsCompactObstacleSweep K input src τ := by
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let R (n : ℕ) : ℝ := n+B+1
  have hR : Tendsto R atTop atTop := tendsto_atTop_add_const_right atTop _ (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  have hrad (n : ℕ) : K ⊆ ball 0 (R n) := by
    intro x hx; simp only [mem_ball,dist_zero_right]; dsimp [R]; linarith [hB x hx,Nat.cast_nonneg (α := ℝ) n]
  let H n z := diskObstacleMeasure hK (R n) z
  have hmon (z : ℂ) : Monotone (fun n => H n z) := fun n m hn => diskObstacleMeasure_mono hK (hrad n)
    (by dsimp [R]; exact add_le_add_left (add_le_add_left (Nat.cast_le.mpr hn) _) _) z
  let L (z : ℂ) := increasingMeasureLimit (fun n => H n z) (hmon z)
  have hLmeas : Measurable L := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have he (z : ℂ) : L z S = ⨆ n, H n z S := increasingMeasureLimit_apply _ hS
    simp_rw [he]
    exact Measurable.iSup fun n => (Measure.measurable_coe hS).comp (diskObstacleMeasure_measurable _ _)
  have hmass₀ (z : ℂ) : L z univ ≤ 1 := by
    rw [show L z univ = _ from increasingMeasureLimit_apply _ MeasurableSet.univ]
    exact iSup_le fun n => diskObstacleMeasure_mass_le _ _ _
  haveI (z : ℂ) : IsFiniteMeasure (L z) := ⟨(hmass₀ z).trans_lt ENNReal.one_lt_top⟩
  have hmass (z : ℂ) (hz : z ∉ K) : L z univ = 1 :=
    increasingMeasureLimit_mass (hmon z) (diskObstacleMeasure_mass_tendsto hK hη hR hz)
  have hsupport (z : ℂ) : L z Kᶜ = 0 := by
    rw [show L z Kᶜ = _ from increasingMeasureLimit_apply _ hK.measurableSet.compl]
    simp only [H,diskObstacleMeasure,Measure.restrict_apply hK.measurableSet.compl,compl_inter_self,measure_empty,iSup_const]
  let κ : Kernel ℂ ℂ := ⟨fun z => if z ∈ K then Measure.dirac z else L z,
    Measure.measurable_dirac.piecewise hK.measurableSet hLmeas⟩
  have hkIn {z : ℂ} (h : z ∈ K) : κ z = Measure.dirac z := if_pos h
  have hkOut {z : ℂ} (h : z ∉ K) : κ z = L z := if_neg h
  letI : IsMarkovKernel κ := ⟨fun z => ⟨by
    by_cases hz : z ∈ K
    · simp [hkIn hz]
    · rw [hkOut hz]; exact hmass _ hz⟩⟩
  let μ := (src:Measure ℂ)
  let ρ := μ.restrict Kᶜ
  let σ := κ ∘ₘ ρ
  let τ : FiniteMeasure ℂ := ⟨μ.restrict K+σ,inferInstance⟩
  have hσ (S : Set ℂ) (hs : MeasurableSet S) : σ S = ∫⁻ z, (κ z) S ∂ρ := Measure.bind_apply hs κ.measurable.aemeasurable
  have hσK : σ Kᶜ = 0 := by
    rw [hσ _ hK.measurableSet.compl,lintegral_eq_zero_iff (κ.measurable_coe hK.measurableSet.compl)]
    filter_upwards [ae_restrict_mem hK.measurableSet.compl] with z hz
    rw [hkOut hz]; exact hsupport z
  choose carrier hsing hpolar hdom using fun n => exists_openComponentMeasure_carrier (domOpen hK (R n)) (domBound _ _) hinput
  let C := Measure.sum carrier
  have hσC : σ ≪ C := by
    apply Measure.AbsolutelyContinuous.mk
    intro S hS hz
    rw [show C S = _ from Measure.sum_apply _ hS,ENNReal.tsum_eq_zero] at hz
    rw [hσ _ hS,lintegral_eq_zero_iff (κ.measurable_coe hS)]
    filter_upwards [ae_restrict_mem hK.measurableSet.compl] with z hnot
    change κ z S = 0
    rw [hkOut hnot,show L z S = _ from increasingMeasureLimit_apply _ hS,ENNReal.iSup_eq_zero]
    intro n
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hdom n z (hz n))) bot_le
  refine ⟨τ,?_,?_,⟨σ,rfl,(Measure.MutuallySingular.sum_right.mpr hsing).mono_ac Measure.AbsolutelyContinuous.rfl hσC,?_⟩,?_⟩
  · apply NNReal.coe_injective
    change (μ.restrict K+σ).real univ = μ.real univ
    rw [measureReal_add_apply,measureReal_restrict_apply_univ]
    have he : σ univ = ρ univ := by rw [hσ _ MeasurableSet.univ]; simp
    rw [show σ.real univ = μ.real Kᶜ from congrArg ENNReal.toReal (he.trans (Measure.restrict_apply_univ _))]
    exact measureReal_add_measureReal_compl hK.measurableSet
  · change (μ.restrict K+σ) Kᶜ = 0
    simp [Measure.restrict_apply,hK.measurableSet.compl,hσK]
  · intro ξ
    have hs : MeasurableSet {z | canonicalPotential ξ z = ⊥} :=
      (canonicalPotential_upperSemicontinuous ξ).measurable (measurableSet_singleton (⊥:EReal))
    apply hσC
    rw [show C _ = _ from Measure.sum_apply _ hs, ENNReal.tsum_eq_zero]
    exact fun n => hpolar n ξ
  · intro η ξ hη' hξ
    obtain ⟨f,he,hf⟩ := hη'.difference_test hK hξ
    simp_rw [← he]
    have hm (z : ℂ) (hz : z ∉ K) : (∫ x, f x ∂κ z) = f z := by
      rw [hkOut hz]
      exact tendsto_nhds_unique (increasingMeasureLimit_integral (hmon z) f) (diskObstacleMeasure_integral_tendsto hK hη hR hz f hf)
    have hs : (∫ x, f x ∂σ) = ∫ x, f x ∂ρ := by
      change (∫ x, f x ∂κ ∘ₘ ρ) = _
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (f.integrable _)]
      exact integral_congr_ae ((ae_restrict_mem hK.measurableSet.compl).mono fun z hz => hm z hz)
    change (∫ x, f x ∂(μ.restrict K+σ)) = _
    rw [integral_add_measure (f.integrable _) (f.integrable _),hs]
    exact integral_add_compl hK.measurableSet (f.integrable _)

end ZeroEvolution
