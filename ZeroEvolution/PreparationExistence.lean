/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.PolynomialPotential
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open TopologicalSpace Filter Set MeasureTheory Polynomial ProbabilityTheory Finset
open scoped Topology
namespace ZeroEvolution

private theorem frequency_limit (μ : ProbabilityMeasure ℂ) {A : Set ℂ} (ha : MeasurableSet A) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => (μ:Measure ℂ)),
      Tendsto (fun n : ℕ => (∑ i ∈ range n, A.indicator (fun _ => (1:ℝ)) (x i))/n) atTop (𝓝 ((μ:Measure ℂ).real A)) := by
  let f := A.indicator (fun _ => (1:ℝ))
  let ν := Measure.infinitePi (fun _ : ℕ => (μ:Measure ℂ))
  have hf : Measurable f := measurable_const.indicator ha
  have hi : Integrable f (μ:Measure ℂ) := (integrable_const _).indicator ha
  have hp (i : ℕ) : MeasurePreserving (Function.eval i) ν (μ:Measure ℂ) := measurePreserving_eval_infinitePi _ i
  have hInd := iIndepFun_infinitePi (P := fun _ : ℕ => (μ:Measure ℂ)) (X := fun _ => f) (fun _ => hf)
  have H := strong_law_ae_real (μ := ν) (fun i (x : ℕ → ℂ) => f (x i))
    ((hp 0).integrable_comp_of_integrable hi) (fun i j hij => hInd.indepFun hij)
    (fun i => ((hp i).hasLaw.identDistrib (hp 0).hasLaw).comp hf)
  have he : (∫ x, f (x 0) ∂ν) = (μ:Measure ℂ).real A := by
    rw [← integral_map (hp 0).measurable.aemeasurable hf.aestronglyMeasurable,(hp 0).map_eq]
    simp [f,integral_indicator_const _ ha,smul_eq_mul]
  exact he ▸ H

/-- Every planar probability measure has a deterministic preparation of
every degree. One sequence of sample points works on all finite unions
of elements of a countable topological basis. -/
theorem exists_preparation (μ : FiniteMeasure ℂ) (hm : μ.mass = 1) :
    ∃ P : ℕ → ℂ[X], Prepares P μ := by
  classical
  obtain ⟨ν,rfl⟩ : μ ∈ range ProbabilityMeasure.toFiniteMeasure := by
    rw [ProbabilityMeasure.range_toFiniteMeasure]; exact hm
  let B := ↥(countableBasis ℂ)
  haveI : Countable B := (countable_countableBasis ℂ).to_subtype
  let U (s : Finset B) := ⋃ b ∈ s, (b:Set ℂ)
  have hU (s : Finset B) : IsOpen (U s) := isOpen_iUnion fun b => isOpen_iUnion fun _ => isOpen_of_mem_countableBasis b.property
  obtain ⟨x,hx⟩ := (ae_all_iff.mpr (fun s : Finset B => frequency_limit ν (hU s).measurableSet)).exists
  let Z (n : ℕ) := (Multiset.range n).map x
  let P (n : ℕ) := ((Z n).map (fun b => X-C b)).prod
  have hP n : (P n).roots = Z n := roots_multiset_prod_X_sub_C _
  have hdeg n : (P n).natDegree = n := by rw [← IsAlgClosed.card_roots_eq_natDegree,hP]; simp [Z]
  refine ⟨P,⟨fun n => ⟨(monic_multisetProd_X_sub_C _).ne_zero,hdeg n⟩,?_⟩⟩
  let E (n : ℕ) := zeroMeasure (n+1) (P (n+1))
  have hm' (n : ℕ) : E n ∈ Set.range ProbabilityMeasure.toFiniteMeasure := by
    rw [ProbabilityMeasure.range_toFiniteMeasure]
    simp [E,zeroMeasure_mass,hdeg]
  choose η hη using hm'
  apply (tendsto_add_atTop_iff_nat 1).mp
  change Tendsto E _ _
  rw [show E = (ProbabilityMeasure.toFiniteMeasure ∘ η) from funext (fun n => (hη n).symm),
    ← ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  let t (s : Finset B) := s.filter fun b : B => b.val ⊆ G
  have hs (s : Finset B) : U (t s) ⊆ G := by
    intro y hy
    obtain ⟨b,hb,hy⟩ := mem_iUnion₂.mp hy
    exact (mem_filter.mp hb).2 hy
  have hUnion : (⋃ s, U (t s)) = G := by
    refine Subset.antisymm (iUnion_subset hs) (fun y hy => ?_)
    obtain ⟨V,hV,hy',hVG⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open hy hG
    let b : B := ⟨V,hV⟩
    exact mem_iUnion.mpr ⟨{b},mem_iUnion₂.mpr ⟨b,mem_filter.mpr ⟨mem_singleton_self _,hVG⟩,hy'⟩⟩
  have hmono : Monotone (fun s => U (t s)) := by
    intro s s' h y hy
    obtain ⟨b,hb,hy'⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨b,mem_filter.mpr ⟨h (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩,hy'⟩
  rw [← hUnion,hmono.measure_iUnion]
  apply iSup_le
  intro s
  let A := U (t s)
  let f := A.indicator (fun _ => (1:ℝ))
  have he (n : ℕ) : (η n : Measure ℂ).real A = (∑ i ∈ range (n+1), f (x i))/(n+1:ℕ) := by
    have hh := congrArg (fun ρ : FiniteMeasure ℂ => ∫ z, f z ∂(ρ:Measure ℂ)) (hη n)
    have hI : (∫ z, f z ∂((η n):Measure ℂ)) = (η n : Measure ℂ).real A := by
      rw [show f = A.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator (hU (t s)).measurableSet,setIntegral_const,smul_eq_mul,mul_one]
    rw [← hI]
    apply hh.trans
    simp [E,zeroMeasure,hP,FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,(counting_integral_data _ _).2,
      Z,Multiset.map_map,Finset.sum,NNReal.smul_def,smul_eq_mul,div_eq_inv_mul,Function.comp_def,mul_add]
  have hReal : Tendsto (fun n => (η n : Measure ℂ).real A) atTop (𝓝 ((ν:Measure ℂ).real A)) := by
    simpa only [he,Function.comp_def,A,f] using (hx (t s)).comp (tendsto_add_atTop_nat 1)
  have hlim := (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top (η n:Measure ℂ) A) (measure_ne_top (ν:Measure ℂ) A)).mp hReal
  apply hlim.liminf_eq.ge.trans
  exact liminf_le_liminf (.of_forall fun n => measure_mono ((hs s).trans (le_of_eq hUnion.symm)))

end ZeroEvolution
