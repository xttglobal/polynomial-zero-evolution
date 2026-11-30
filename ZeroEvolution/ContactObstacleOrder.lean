/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactSweepExhaustion
import Mathlib.Topology.UrysohnsBounded
import Mathlib.MeasureTheory.Integral.Regular

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology ENNReal BoundedContinuousFunction
namespace ZeroEvolution

/-- On the obstacle itself the hitting measures increase as the outer
boundary of the enclosing disk recedes, as a measure inequality on all
Borel sets. -/
theorem harmonicMeasure_nested_obstacle_restrict {b a : ℂ} {r R : ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hKr : K ⊆ ball b r) (hr : r ≤ R) {σ τ : ProbabilityMeasure ℂ}
    (hσ : IsHarmonicMeasure (connectedComponentIn (ball b r \ K) a) a σ)
    (hτ : IsHarmonicMeasure (connectedComponentIn (ball b R \ K) a) a τ) :
    (σ:Measure ℂ).restrict K ≤ (τ:Measure ℂ).restrict K := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,
    (hA.inter hK.measurableSet).measure_eq_iSup_isCompact_of_ne_top (measure_ne_top (σ:Measure ℂ) _)]
  apply iSup_le; intro L; apply iSup_le; intro hL; apply iSup_le; intro hc
  apply le_trans _ (measure_mono (μ := (τ:Measure ℂ)) hL)
  rw [L.measure_eq_iInf_isOpen (τ:Measure ℂ)]
  refine le_iInf₂ fun U hLU => le_iInf fun ho => ?_
  let V := U ∩ ball b r
  have hLV : L ⊆ V := subset_inter hLU (hL.trans (inter_subset_right.trans hKr))
  obtain ⟨f,h₀,h₁,hf⟩ := exists_bounded_zero_one_of_closed (ho.inter isOpen_ball).isClosed_compl hc.isClosed
    (disjoint_compl_left_iff_subset.mpr hLV)
  have hz (z : ℂ) (hs : z ∈ sphere b r) : f z = 0 := h₀ (fun hv => (lt_irrefl r) (hs ▸ hv.2))
  have hm := harmonicMeasure_nested_obstacle hK hr hσ hτ f (fun z => (hf z).1) hz
  have hleft : (σ:Measure ℂ) L ≤ ENNReal.ofReal (∫ z, f z ∂(σ:Measure ℂ)) :=
    (f.integrable _).measure_le_integral (.of_forall fun z => (hf z).1) (fun z hz => (h₁ hz).ge)
  have hright : ENNReal.ofReal (∫ z, f z ∂(τ:Measure ℂ)) ≤ (τ:Measure ℂ) U :=
    integral_le_measure (fun z _ => (hf z).2) (fun z hz => (h₀ (fun hv => hz hv.1)).le)
  exact hleft.trans ((ENNReal.ofReal_le_ofReal hm).trans hright)

/-- A countable increasing sequence of finite sweeps has a setwise
limit. Its values on Borel sets are the suprema of the hitting masses.
This characterization also preserves mutual singularity against any
fixed measure that is singular to each sweep. -/
def increasingMeasureLimit (ν : ℕ → Measure ℂ) (hm : Monotone ν) : Measure ℂ :=
  Measure.ofMeasurable (fun S _ => ⨆ n, ν n S) (by simp) (by
    intro S hS hd
    simp_rw [measure_iUnion hd hS,← lintegral_count]
    exact (lintegral_iSup (fun n => measurable_of_countable _)
      (fun n m h k => hm h (S k))).symm)

theorem increasingMeasureLimit_apply {ν : ℕ → Measure ℂ} (hm : Monotone ν) {S : Set ℂ} (hS : MeasurableSet S) :
    increasingMeasureLimit ν hm S = ⨆ n, ν n S := Measure.ofMeasurable_apply _ hS

theorem increasingMeasureLimit_singular {ν : ℕ → Measure ℂ} (hm : Monotone ν)
    {μ : Measure ℂ} (hs : ∀ n, μ ⟂ₘ ν n) : μ ⟂ₘ increasingMeasureLimit ν hm := by
  have hsum := Measure.MutuallySingular.sum_right.mpr hs
  apply hsum.mono_ac Measure.AbsolutelyContinuous.rfl
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hz
  rw [Measure.sum_apply _ hS,ENNReal.tsum_eq_zero] at hz
  simp [increasingMeasureLimit_apply hm hS, hz]

theorem increasingMeasureLimit_mass {ν : ℕ → Measure ℂ} (hm : Monotone ν) {M : ℝ≥0∞}
    (hM : Tendsto (fun n => ν n univ) atTop (𝓝 M)) : increasingMeasureLimit ν hm univ = M := by
  rw [increasingMeasureLimit_apply hm MeasurableSet.univ]
  exact tendsto_nhds_unique (tendsto_atTop_iSup (fun n m h => hm h univ)) hM

end ZeroEvolution
