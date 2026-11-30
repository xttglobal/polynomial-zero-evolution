/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CompactRoots
import ZeroEvolution.HeatScaling

noncomputable section
open Filter Set Metric MeasureTheory Polynomial
open scoped Topology
namespace ZeroEvolution

private theorem disk_retraction {R : ℝ} (hR : 0 ≤ R) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (∀ z, ‖f z‖ ≤ R) ∧ ∀ z, ‖z‖ ≤ R → f z = z := by
  rcases eq_or_lt_of_le hR with h|h
  · subst R
    exact ⟨fun _ => 0,continuous_const,fun _ => by simp,fun z hz => (norm_le_zero_iff.mp hz).symm⟩
  let f (z : ℂ) := (R/max R ‖z‖) • z
  have hr (z : ℂ) : 0 < max R ‖z‖ := lt_max_of_lt_left h
  refine ⟨f,(continuous_const.div (continuous_const.max continuous_norm) (fun z => (hr z).ne')).smul continuous_id,?_,?_⟩
  · intro z
    dsimp only [f]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos h (hr z)),div_mul_eq_mul_div,div_le_iff₀ (hr z)]
    gcongr; exact le_max_right .. 
  · intro z hz
    simp [f,max_eq_left hz,h.ne']

private theorem finiteMeasure_map_fixed {μ : FiniteMeasure ℂ} {f : ℂ → ℂ} (hf : ∀ᵐ x ∂(μ:Measure ℂ), f x = x) :
    μ.map f = μ := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map]
  exact (Measure.map_congr (g := id) hf).trans Measure.map_id

/-- From any preparation of a measure supported in a closed disk, construct
a preparation with every individual root in that same disk. -/
theorem Prepares.with_roots_in_disk {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ᵐ z ∂(μ:Measure ℂ), ‖z‖ ≤ R) :
    ∃ Q : ℕ → ℂ[X], Prepares Q μ ∧ ∀ n, ∀ a ∈ (Q n).roots, ‖a‖ ≤ R := by
  obtain ⟨f,hf,hbound,hfix⟩ := disk_retraction hR
  let s (n : ℕ) := (P n).roots.map f
  let Q (n : ℕ) := ((s n).map (fun a => X-C a)).prod
  have hq (n : ℕ) : (Q n).roots = s n := roots_multiset_prod_X_sub_C _
  refine ⟨Q,⟨fun n => ⟨(monic_multisetProd_X_sub_C _).ne_zero,?_⟩,?_⟩,?_⟩
  · rw [← IsAlgClosed.card_roots_eq_natDegree,hq]
    simpa only [s,Multiset.card_map,IsAlgClosed.card_roots_eq_natDegree] using (hp.1 n).2
  · have H := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp.2 hf
    rw [finiteMeasure_map_fixed (hs.mono fun z hz => hfix z hz)] at H
    simpa only [zeroMeasure,hq,FiniteMeasure.map_smul,counting_map _ hf.measurable] using H
  · intro n a ha
    rw [hq] at ha
    obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
    exact hbound b

private theorem roots_to_ae (N : ℕ) (P : ℂ[X]) {S : Set ℂ} (h : ∀ a ∈ P.roots, a ∈ S) :
    ∀ᵐ x ∂(zeroMeasure N P : Measure ℂ), x ∈ S := by
  have H (s : Multiset ℂ) (hs : ∀ z ∈ s, z ∈ S) : ∀ᵐ z ∂(counting s : Measure ℂ), z ∈ S := by
    induction s using Multiset.induction_on with
    | empty => simp [counting]
    | cons a s ih =>
      have eq : counting (a ::ₘ s) = point a + counting s := by simp [counting]
      rw [eq,FiniteMeasure.toMeasure_add,ae_add_measure_iff]
      exact ⟨by simpa [point,ae_dirac_eq] using hs a (Multiset.mem_cons_self _ _),
        ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))⟩
  rw [zeroMeasure,FiniteMeasure.toMeasure_smul]
  exact Measure.ae_smul_measure (H _ h) _

private theorem disk_supported_limit {Z : ℕ → FiniteMeasure ℂ} {η : FiniteMeasure ℂ}
    (hZ : Tendsto Z atTop (𝓝 η)) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ n, ∀ᵐ z ∂(Z n : Measure ℂ), ‖z‖ ≤ R) : ∀ᵐ z ∂(η:Measure ℂ), ‖z‖ ≤ R := by
  obtain ⟨f,hf,hbound,he⟩ := disk_retraction hR
  have hfix (n : ℕ) := finiteMeasure_map_fixed ((hs n).mono fun z hz => he z hz)
  have hlim := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hZ hf
  simp only [hfix] at hlim
  have eq := tendsto_nhds_unique hlim hZ
  rw [← eq,FiniteMeasure.toMeasure_map]
  exact (ae_map_iff hf.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)).mpr (.of_forall hbound)

/-- Every common heat law for a compact preparation is supported in the
quantitative enlarged disk, even if individual roots of the supplied
preparation are arbitrarily distant. -/
theorem Prepares.compact_heat_output {P : ℕ → ℂ[X]} {μ ν : FiniteMeasure ℂ} (hp : Prepares P μ)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ᵐ z ∂(μ:Measure ℂ), ‖z‖ ≤ R) (τ : ℂ)
    (h : ∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n τ (Q n))) atTop (𝓝 ν)) :
    ∀ᵐ z ∂(ν:Measure ℂ), ‖z‖ ≤ R+2*Real.sqrt ‖τ‖ := by
  obtain ⟨Q,hQ,hroots⟩ := hp.with_roots_in_disk hR hs
  apply disk_supported_limit (h Q hQ) (add_nonneg hR (by positivity))
  exact fun n => roots_to_ae n _ (fun z hz => heat_roots_disk (hQ.1 _).2.le τ (hroots n) hz)

private theorem derivative_roots_disk_aux {P : ℂ[X]} {R : ℝ} (h : ∀ a ∈ P.roots, ‖a‖ ≤ R) :
    ∀ a ∈ P.derivative.roots, ‖a‖ ≤ R := by
  intro z hz
  have hd : 0 < P.natDegree := by
    by_contra! hdeg
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [he] at hz
    simp at hz
  have mem (Q : ℂ[X]) (x : ℂ) : x ∈ Q.rootSet ℂ ↔ x ∈ Q.roots := by
    simp [rootSet_def,aroots_def]
  have ht := (P.rootSet_derivative_subset_convexHull_rootSet (natDegree_pos_iff_degree_pos.mp hd))
    ((mem _ _).mpr hz)
  have hsub : P.rootSet ℂ ⊆ closedBall (0:ℂ) R :=
    fun x hx => by simpa [mem_closedBall] using h x ((mem _ _).mp hx)
  have H := (convexHull_min hsub (convex_closedBall (0:ℂ) R)) ht
  simpa [mem_closedBall] using H

theorem macDerivative_roots_disk (k : ℕ) {P : ℂ[X]} {R : ℝ} (h : ∀ a ∈ P.roots, ‖a‖ ≤ R) :
    ∀ a ∈ (macDerivative k P).roots, ‖a‖ ≤ R := by
  rw [macDerivative_roots]
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact derivative_roots_disk_aux ih

theorem Prepares.compact_derivative_output {P : ℕ → ℂ[X]} {μ ν : FiniteMeasure ℂ} (hp : Prepares P μ)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ᵐ z ∂(μ:Measure ℂ), ‖z‖ ≤ R) (k : ℕ → ℕ)
    (h : ∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (macDerivative (k n) (Q n))) atTop (𝓝 ν)) :
    ∀ᵐ z ∂(ν:Measure ℂ), ‖z‖ ≤ R := by
  obtain ⟨Q,hQ,hroots⟩ := hp.with_roots_in_disk hR hs
  exact disk_supported_limit (h Q hQ) hR (fun n => roots_to_ae n _ (macDerivative_roots_disk _ (hroots n)))

end ZeroEvolution

