/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessHeat
import ZeroEvolution.TightnessDerivative
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

noncomputable section
open Polynomial MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

/-- Prokhorov compactness for the weak topology used for the normalized zero measures,
whose masses may vary with the differentiation schedule. -/
theorem compact_closure_of_tight {ν : ℕ → FiniteMeasure ℂ} (hm : ∀ n, (ν n).mass ≤ 1)
    (ht : IsTightMeasureSet (range fun n => (ν n : Measure ℂ))) :
    IsCompact (closure (range ν)) := by
  obtain ⟨u, _, hu, hu₀⟩ :
      ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  have h (i : ℕ) : ∃ K : Set ℂ, IsCompact K ∧ ∀ n, ν n Kᶜ ≤ u i := by
    obtain ⟨K, hc, he⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht (u i)
      (by exact_mod_cast hu i)
    exact ⟨K, hc, fun n => ENNReal.coe_le_coe.mp (by rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]; exact he _ (mem_range_self n))⟩
  choose K hK hs using h
  apply (isCompact_setOf_finiteMeasure_mass_le_compl_isCompact_le 1 hu₀ hK
    (Or.inl inferInstance)).closure_of_subset
  rintro ν' ⟨n,rfl⟩
  exact ⟨hm n, fun i => hs i n⟩

theorem Prepares.heat_compact_closure {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (τ : ℂ) : IsCompact (closure (range (fun n => zeroMeasure n (heat n τ (P n))))) := by
  apply compact_closure_of_tight _ (hp.heat_tight τ)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [zeroMeasure_mass, heat_natDegree (hp.1 n).2, div_self (by exact_mod_cast hn : (n : ℝ≥0) ≠ 0)]

theorem Prepares.derivative_compact_closure {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    IsCompact (closure (range (fun n => zeroMeasure n (macDerivative (k n) (P n))))) := by
  apply compact_closure_of_tight _ (hp.derivative_tight k hk)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [zeroMeasure_mass, macDerivative_natDegree, (hp.1 n).2, div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le n (k n)

/-- A sequence realizes every cluster point of finite planar measures. At
a nonzero measure, use the probability normalization and the mass as coordinates.
At zero it suffices for the masses to converge. -/
theorem finiteMeasure_sequence_of_cluster {E : Type*} [Nonempty E] [TopologicalSpace E]
    [PseudoMetrizableSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : ℕ → FiniteMeasure E} {η : FiniteMeasure E}
    (h : MapClusterPt η atTop ν) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 η) := by
  by_cases hη : η = 0
  · subst η
    have hh := h.continuousAt_comp FiniteMeasure.continuous_mass.continuousAt
    obtain ⟨φ, hφ, hlim⟩ := hh.tendsto_subseq
    exact ⟨φ, hφ, FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa only [Function.comp_def, FiniteMeasure.zero_mass] using hlim)⟩
  · let F := fun μ : FiniteMeasure E => (μ.normalize, μ.mass)
    have hc : ContinuousAt F η :=
      (FiniteMeasure.tendsto_normalize_of_tendsto (μs := id) tendsto_id hη).prodMk_nhds
        FiniteMeasure.continuous_mass.continuousAt
    obtain ⟨φ, hφ, hlim⟩ := (h.continuousAt_comp hc).tendsto_subseq
    have hc₁ := (continuous_fst.tendsto _).comp hlim
    have hc₂ := (continuous_snd.tendsto _).comp hlim
    exact ⟨φ, hφ, FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hc₁ hc₂⟩

theorem finiteMeasure_subsequence {E : Type*} [Nonempty E] [TopologicalSpace E]
    [PseudoMetrizableSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : ℕ → FiniteMeasure E} (hc : IsCompact (closure (range ν))) :
    ∃ η : FiniteMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 η) := by
  obtain ⟨η, _, hh⟩ := hc.exists_mapClusterPt_of_frequently (l := atTop)
    (Frequently.of_forall fun n : ℕ => subset_closure (mem_range_self (f := ν) n))
  exact ⟨η, finiteMeasure_sequence_of_cluster hh⟩

theorem Prepares.heat_subsequence {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (τ : ℂ) : ∃ η : FiniteMeasure ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ η.mass = 1 ∧
      Tendsto (fun i => zeroMeasure (φ i) (heat (φ i) τ (P (φ i)))) atTop (𝓝 η) := by
  obtain ⟨η, φ, hφ, hl⟩ := finiteMeasure_subsequence (hp.heat_compact_closure τ)
  refine ⟨η, φ, hφ, tendsto_nhds_unique hl.mass ?_, hl⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop 0] with i hi
  simp [heat_natDegree (hp.1 (φ i)).2 τ, hi.ne']

theorem Prepares.derivative_subsequence {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : Tendsto (fun n => (k n : ℝ)/n) atTop (𝓝 t)) :
    ∃ η : FiniteMeasure ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (η.mass : ℝ) = 1-t ∧
      Tendsto (fun i => zeroMeasure (φ i) (macDerivative (k (φ i)) (P (φ i)))) atTop (𝓝 η) := by
  obtain ⟨η, φ, hφ, hl⟩ := finiteMeasure_subsequence (hp.derivative_compact_closure k hk)
  refine ⟨η, φ, hφ, tendsto_nhds_unique (NNReal.tendsto_coe.mpr hl.mass) ?_, hl⟩
  have hm := tendsto_const_nhds (x := (1:ℝ)) |>.sub (ht.comp hφ.tendsto_atTop)
  apply hm.congr'
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply, zeroMeasure_mass, macDerivative_natDegree, (hp.1 (φ i)).2,
    NNReal.coe_div, NNReal.coe_natCast, Nat.cast_sub (hk _), sub_div,
    div_self (by exact_mod_cast hi.ne' : (φ i : ℝ) ≠ 0)]

end ZeroEvolution
