/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HermiteTransformLimit
import ZeroEvolution.StieltjesInversion
import ZeroEvolution.Tightness

noncomputable section
open Set MeasureTheory Polynomial Complex Filter Metric
open scoped Topology BoundedContinuousFunction NNReal
namespace ZeroEvolution

def hermiteLaw (N : ℕ) (h : ℝ) (j : ℕ) : FiniteMeasure ℂ := zeroMeasure j (heat N (-h) (X^j))

private theorem counting_null (s : Multiset ℂ) (A : Set ℂ) (he : ∀ z ∈ s, z ∉ A) :
    counting s A = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons b s ih =>
    have hb := he b (Multiset.mem_cons_self ..)
    have hs := ih fun z hz => he z (Multiset.mem_cons_of_mem hz)
    simp only [counting, Multiset.map_cons, Multiset.sum_cons]
    change (point b + counting s) A = 0
    rw [FiniteMeasure.coeFn_add, Pi.add_apply, hs, add_zero]
    change ((Measure.dirac b) A).toNNReal = 0
    simp [Measure.dirac_apply, hb]

private theorem zeroMeasure_null (N : ℕ) (P : ℂ[X]) (A : Set ℂ) (h : ∀ z ∈ P.roots, z ∉ A) :
    zeroMeasure N P A = 0 := by
  rw [zeroMeasure, FiniteMeasure.smul_apply, counting_null _ _ h, smul_zero]

private theorem counting_integral_complex (f : ℂ →ᵇ ℂ) (s : Multiset ℂ) :
    ∫ z, f z ∂(counting s) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons b s ih =>
    simp only [counting, Multiset.map_cons, Multiset.sum_cons]
    change (∫ z, f z ∂((point b + counting s : FiniteMeasure ℂ) : Measure ℂ)) = _
    rw [FiniteMeasure.toMeasure_add, integral_add_measure (f.integrable _) (f.integrable _), ih]
    simp [point]

theorem hermiteLaw_real {N j : ℕ} (hj : j ≤ N) {h : ℝ} (hh : 0 ≤ h) :
    ((hermiteLaw N h j).map Complex.re).map Complex.ofReal = hermiteLaw N h j := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
    Measure.map_map Complex.continuous_ofReal.measurable Complex.continuous_re.measurable]
  change Measure.map (Complex.ofReal ∘ Complex.re) _ = _
  conv_rhs => rw [← Measure.map_id (μ := (hermiteLaw N h j : Measure ℂ))]
  apply Measure.map_congr
  rw [Filter.EventuallyEq, ae_iff]
  apply (FiniteMeasure.null_iff_toMeasure_null _ _).mp
  apply zeroMeasure_null
  intro z hz
  exact not_not.mpr (Complex.ext rfl (by simpa using (hermite_root_support hj hh (isRoot_of_mem_roots hz)).1.symm))

theorem hermiteLaw_transform {N j : ℕ} (hj : j ≤ N) {h : ℝ} (hh : 0 ≤ h)
    {z : ℂ} (hz : z.im ≠ 0) :
    realStieltjes ((hermiteLaw N h j).map Complex.re) z = hermiteTransform N h j z := by
  let K : ℂ[X] := heat N (-h) (X^j)
  have hn : K.eval z ≠ 0 := hermiteValue_ne_zero_of_im hj hh hz
  let f := (resolventTest z hz).compContinuous ⟨Complex.re, Complex.continuous_re⟩
  change (∫ t, resolventTest z hz t ∂((zeroMeasure j K).map Complex.re)) = _
  rw [FiniteMeasure.toMeasure_map, integral_map Complex.continuous_re.aemeasurable
    (resolventTest z hz).continuous.aestronglyMeasurable]
  change (∫ x, f x ∂(zeroMeasure j K)) = _
  rw [zeroMeasure, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, counting_integral_complex]
  have he : K.roots.map (fun x => f x) = K.roots.map (fun b => (z-b)⁻¹) := by
    apply Multiset.map_congr rfl
    intro b hb
    have hr : (b.re:ℂ) = b := Complex.ext rfl (by simpa using (hermite_root_support hj hh (isRoot_of_mem_roots hb)).1.symm)
    change (z-(b.re:ℂ))⁻¹ = _
    rw [hr]
  rw [he, ← rootSum, ← eval_derivative_div K hn]
  change ((j:ℝ≥0)⁻¹) • (K.derivative.eval z / K.eval z) = K.derivative.eval z / ((j:ℂ)*K.eval z)
  simp [NNReal.smul_def, Complex.real_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

private theorem hermiteLaw_compact {N j : ℕ} (hj : j ≤ N) {h : ℝ} (hh : 0 ≤ h) :
    let ν := (hermiteLaw N h j).map Complex.re
    ν.mass ≤ 1 ∧ ν (closedBall (0:ℝ) (2*Real.sqrt h))ᶜ = 0 := by
  constructor
  · apply (FiniteMeasure.mass_map_le ..).trans
    simp only [hermiteLaw, zeroMeasure_mass, heat_natDegree_preserved, natDegree_X_pow]
    by_cases e : j = 0
    · simp [e]
    · simp [e]
  · rw [FiniteMeasure.map_apply _ Complex.continuous_re.measurable measurableSet_closedBall.compl]
    apply zeroMeasure_null
    intro b hb
    have hr := (hermite_root_support hj hh (isRoot_of_mem_roots hb)).2
    have hle : h*j/N ≤ h := by
      by_cases e : N = 0
      · simpa [e] using hh
      · apply (div_le_iff₀ (show 0 < (N:ℝ) by exact_mod_cast Nat.pos_of_ne_zero e)).mpr
        gcongr
    have hn : |b.re| ≤ 2*Real.sqrt h :=
      (Complex.abs_re_le_norm b).trans (hr.trans (by gcongr))
    simpa [mem_closedBall, Real.dist_eq] using hn

/-- Existence of a full weak probability limit for the Hermite zeros.
The last clause identifies its transform, hence determines the law uniquely. -/
theorem hermiteLaw_weak {j : ℕ → ℕ} {s h : ℝ} (hs : 0 < s) (hh : 0 ≤ h)
    (hle : ∀ᶠ n in atTop, j n ≤ n)
    (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 s)) :
    ∃ μ : FiniteMeasure ℝ, μ.mass = 1 ∧
      Tendsto (fun n => hermiteLaw n h (j n)) atTop (𝓝 (μ.map Complex.ofReal)) ∧
      ∀ z : ℂ, z.im ≠ 0 → StieltjesBranch (h*s) z (realStieltjes μ z) := by
  let u n := (hermiteLaw n h (j n)).map Complex.re
  let A := {ν : FiniteMeasure ℝ | ν.mass ≤ 1 ∧ ν (closedBall (0:ℝ) (2*Real.sqrt h))ᶜ = 0}
  have hc : IsCompact A := isCompact_setOf_finiteMeasure_le_of_isCompact _ (isCompact_closedBall ..)
  have hu : ∀ᶠ n in atTop, u n ∈ A := hle.mono fun _ hn => hermiteLaw_compact hn hh
  have branch (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) {μ : FiniteMeasure ℝ}
      (hμ : Tendsto (u ∘ φ) atTop (𝓝 μ)) (z : ℂ) (hz : z.im ≠ 0) :
      StieltjesBranch (h*s) z (realStieltjes μ z) := by
    obtain ⟨m,hm,he⟩ := hermiteTransform_limit hs hh hle hj hz
    have heq := tendsto_nhds_unique_of_eventuallyEq (realStieltjes_weak hμ hz) (he.comp hφ)
      ((hφ.eventually hle).mono fun n hn => hermiteLaw_transform hn hh hz)
    rwa [heq]
  obtain ⟨μ,_,hhμ⟩ := hc.exists_mapClusterPt_of_frequently hu.frequently
  obtain ⟨φ,hφ,hlim⟩ := finiteMeasure_sequence_of_cluster hhμ
  have hchar := branch φ hφ.tendsto_atTop hlim
  have hfull : Tendsto u atTop (𝓝 μ) := by
    apply tendsto_of_subseq_tendsto
    intro ψ hψ
    obtain ⟨ν,_,hcν⟩ := hc.exists_mapClusterPt_of_frequently (hψ.eventually hu).frequently
    obtain ⟨ξ,hξ,hν⟩ := finiteMeasure_sequence_of_cluster hcν
    have hv := branch (ψ ∘ ξ) (hψ.comp hξ.tendsto_atTop) hν
    have e : ν = μ := realStieltjes_ext fun z hz => stieltjesBranch_unique (mul_nonneg hh hs.le) hz.ne'
      (hv z hz.ne') (hchar z hz.ne')
    exact ⟨ξ, e ▸ hν⟩
  refine ⟨μ, ?_, (FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hfull
    Complex.continuous_ofReal).congr' (hle.mono fun n hn => hermiteLaw_real hn hh), hchar⟩
  apply tendsto_nhds_unique hfull.mass
  apply tendsto_const_nhds.congr'
  filter_upwards [hj.eventually_const_lt hs] with n hn
  have he : j n ≠ 0 := fun e => by simp [e] at hn
  change 1 = (u n).mass
  change 1 = (hermiteLaw n h (j n)).map Complex.re univ
  rw [FiniteMeasure.map_apply _ Complex.continuous_re.measurable MeasurableSet.univ, preimage_univ,
    ← FiniteMeasure.mass, hermiteLaw, zeroMeasure_mass, heat_natDegree_preserved, natDegree_X_pow]
  simp [he]

end ZeroEvolution
