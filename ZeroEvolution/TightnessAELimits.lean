/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessPolynomialCompactness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Filter Set Metric Real Polynomial
open scoped Topology ENNReal
namespace ZeroEvolution

/-- A single subsequence converges almost everywhere on the whole plane whenever
the local L¹ errors go to zero. Select the n-th error on the growing disk of radius n;
the cut-off errors then converge in L¹ on the entire plane. -/
theorem local_L1_subsequence_ae {F : ℕ → ℂ → ℝ} {G : ℂ → ℝ}
    (hI : ∀ n r, IntegrableOn (fun z => F n z - G z) (closedBall 0 r))
    (hL : ∀ r ≥ 0, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) r, |F n z-G z|) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z : ℂ, Tendsto (fun n => F (φ n) z) atTop (𝓝 (G z)) := by
  have h (n : ℕ) : ∃ᶠ j in atTop, (∫ z in closedBall (0 : ℂ) (n:ℝ), |F j z-G z|) ≤ 1/((n : ℝ)+1) :=
    ((hL (n:ℝ) (by positivity)).eventually_le_const (by positivity)).frequently
  obtain ⟨ψ, hψ, he⟩ := extraction_forall_of_frequently h
  let D (n : ℕ) := closedBall (0 : ℂ) (n : ℝ)
  let u (n : ℕ) := (D n).indicator (fun z => F (ψ n) z - G z)
  have hu (i : ℕ) : Integrable (u i) := (hI _ _).integrable_indicator measurableSet_closedBall
  have hnorm (i : ℕ) : (∫ z, ‖u i z‖) ≤ 1/((i:ℝ)+1) := by
    simpa only [u, norm_indicator_eq_indicator_norm, integral_indicator measurableSet_closedBall,
      D, Real.norm_eq_abs] using he i
  have h₀ := squeeze_zero (fun n => integral_nonneg (fun _ => norm_nonneg _)) hnorm
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n => eLpNorm (u n) 1 volume) atTop (𝓝 0) := by
    have heq n : eLpNorm (u n) 1 volume = ENNReal.ofReal (∫ z, ‖u n z‖) := by
      rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm (hu n)]
    simpa [heq] using! ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₀
  have hm : TendstoInMeasure volume u atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (fun n => (hu n).aestronglyMeasurable)
      aestronglyMeasurable_zero (by simpa using h1)
  obtain ⟨θ,hθ,hh⟩ := hm.exists_seq_tendsto_ae
  refine ⟨ψ ∘ θ,hψ.comp hθ, ?_⟩
  filter_upwards [hh] with z hz
  have hd : ∀ᶠ n in atTop, z ∈ D (θ n) := by
    simpa [D, mem_closedBall] using
      (tendsto_natCast_atTop_atTop.comp hθ.tendsto_atTop).eventually_ge_atTop ‖z‖
  have hh' : Tendsto (fun n => F (ψ (θ n)) z-G z) atTop (𝓝 0) := by
    apply hz.congr'
    filter_upwards [hd] with n hn
    exact indicator_of_mem hn _
  simpa using hh'.add_const (G z)

/-- Normalized n-th-root modulus, taking the same scalar input normalization
for every piece in one Taylor cut. -/
def normalizedModulus (N : ℕ) (P Q : ℂ[X]) (z : ℂ) : ℝ :=
  (‖Q.eval z‖ / radialMahler P 1) ^ ((N : ℝ)⁻¹)

theorem normalizedModulus_ae (N : ℕ) {P Q : ℂ[X]} (hp : P ≠ 0) (hq : Q ≠ 0) :
    ∀ᵐ z : ℂ, normalizedModulus N P Q z = exp (inputNormalizedLog N P Q z) := by
  classical
  have hz : ∀ᵐ z : ℂ, z ∉ Q.roots.toFinset := by
    simpa only [ae_iff, not_not, Finset.setOf_mem] using Q.roots.toFinset.finite_toSet.measure_zero (μ := volume)
  filter_upwards [hz] with z h
  have hv : Q.eval z ≠ 0 := fun e => h (by simpa using (mem_roots hq).mpr e)
  have h1 := radialMahler_pos hp zero_lt_one
  rw [normalizedModulus, Real.rpow_def_of_pos (div_pos (norm_pos_iff.mpr hv) h1), inputNormalizedLog,
    log_div (norm_pos_iff.mpr hv).ne' h1.ne', div_eq_mul_inv]

theorem LocallyCollapses.modulus_tendsto {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]}
    (h : LocallyCollapses d P Q) (hp : ∀ n, P n ≠ 0) (hd : ∀ᶠ n in atTop, 0 < d n) (z : ℂ) :
    Tendsto (fun n => normalizedModulus (d n) (P n) (Q n) z) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs := h ‖z‖ (log (ε/2))
  filter_upwards [hs,hd] with n hn hN
  have hm := radialMahler_pos (hp n) zero_lt_one
  have hN' : 0 < (d n : ℝ) := by exact_mod_cast hN
  change dist ((‖(Q n).eval z‖/radialMahler (P n) 1)^((d n : ℝ)⁻¹)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hm.le) _)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  calc
    _ ≤ exp (d n * log (ε/2)) ^ ((d n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hm.le) ((div_le_iff₀ hm).mpr (hn z le_rfl)) (inv_pos.mpr hN').le
    _ = _ := by
      rw [← exp_mul, mul_right_comm, mul_inv_cancel₀ hN'.ne', one_mul, exp_log (half_pos hε)]

/-- Extract a.e. convergence of the polynomial moduli to a specified local L¹ limit. -/
theorem polynomial_modulus_ae_of_local_L1 {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ}
    {c : ℝ} (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0)
    (hL : ∀ R ≥ 0, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) R,
      |inputNormalizedLog (d n) (P n) (Q n) z - (normalizedPotential η z+c)|) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z : ℂ, Tendsto
      (fun i => normalizedModulus (d (φ i)) (P (φ i)) (Q (φ i)) z) atTop
        (𝓝 (exp (normalizedPotential η z+c))) := by
  let U := fun z => normalizedPotential η z+c
  have hI (n : ℕ) (r : ℝ) : IntegrableOn (fun z => inputNormalizedLog (d n) (P n) (Q n) z - U z)
      (closedBall 0 r) := by
    haveI : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) r)) := isFiniteMeasure_restrict.mpr
      (isCompact_closedBall _ _).measure_lt_top.ne
    have h1 := (normalizedPotential_integrableOn (zeroMeasure (d n) (Q n)) r).add (integrable_const (logOffset (d n) (P n) (Q n)))
    have h2 := (normalizedPotential_integrableOn η r).add (integrable_const c)
    apply (h1.sub h2).congr
    filter_upwards [ae_restrict_of_ae (inputNormalizedLog_eq_ae (d n) (P n) (hq n))] with z hz
    simp only [Pi.sub_apply, Pi.add_apply, U, hz]
  obtain ⟨φ,hφ,ha⟩ := local_L1_subsequence_ae hI hL
  refine ⟨φ,hφ, ?_⟩
  filter_upwards [ha, ae_all_iff.mpr (fun i => normalizedModulus_ae (d i) (hp i) (hq i))] with z hz he
  simpa only [he, U, Function.comp_def] using (Real.continuous_exp.tendsto _).comp hz

theorem HasPolynomialLogLimit.ae_subsequence {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]}
    (h : HasPolynomialLogLimit d P Q) (hp : ∀ n, P n ≠ 0) :
    ∃ (σ : FiniteMeasure PoleSphere) (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Q i ≠ 0) ∧
      Tendsto (fun i => logOffset (d i) (P i) (Q i)) atTop (𝓝 c) ∧
      Tendsto (fun i => compactifyPoles (zeroMeasure (d i) (Q i))) atTop (𝓝 σ) ∧
      ∀ᵐ z : ℂ, Tendsto (fun i => normalizedModulus (d (φ i)) (P (φ i)) (Q (φ i)) z)
        atTop (𝓝 (exp (normalizedPotential (finitePoles σ) z+c))) := by
  obtain ⟨σ,c,hq,hs,hm,hL⟩ := h
  obtain ⟨φ,hφ,ha⟩ := polynomial_modulus_ae_of_local_L1 hp hq hL
  exact ⟨σ,c,φ,hφ,hq,hs,hm,ha⟩

/-- A modulus profile records its limiting zero measure when its height is nonzero. -/
def IsModulusProfile (d : ℕ → ℕ) (P Q : ℕ → ℂ[X]) (F : ℂ → ℝ) : Prop :=
  (F = 0 ∧ LocallyCollapses d P Q) ∨ ∃ (σ : FiniteMeasure PoleSphere) (c : ℝ),
    F = (fun z => exp (normalizedPotential (finitePoles σ) z+c)) ∧ (∀ i, Q i ≠ 0) ∧
    Tendsto (fun i => logOffset (d i) (P i) (Q i)) atTop (𝓝 c) ∧
    Tendsto (fun i => compactifyPoles (zeroMeasure (d i) (Q i))) atTop (𝓝 σ)

theorem IsModulusProfile.subsequence {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {F : ℂ → ℝ}
    (h : IsModulusProfile d P Q F) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsModulusProfile (d ∘ φ) (P ∘ φ) (Q ∘ φ) F := by
  rcases h with ⟨he,hc⟩ | ⟨σ,c,he,hq,hs,hm⟩
  · exact Or.inl ⟨he,fun r a => hφ.tendsto_atTop.eventually (hc r a)⟩
  · exact Or.inr ⟨σ,c,he,fun n => hq (φ n),hs.comp hφ.tendsto_atTop,hm.comp hφ.tendsto_atTop⟩

theorem extract_modulus_profile {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} (hp : ∀ i, P i ≠ 0)
    (hd : ∀ᶠ i in atTop, 0 < d i) (h : LocallyCollapses d P Q ∨ HasPolynomialLogLimit d P Q) :
    ∃ (φ : ℕ → ℕ) (F : ℂ → ℝ), StrictMono φ ∧ IsModulusProfile (d ∘ φ) (P ∘ φ) (Q ∘ φ) F ∧
    ∀ᵐ z : ℂ, Tendsto (fun i => normalizedModulus (d (φ i)) (P (φ i)) (Q (φ i)) z)
      atTop (𝓝 (F z)) := by
  rcases h with hc | hl
  · exact ⟨id,0,strictMono_id,Or.inl ⟨rfl,hc⟩,ae_of_all _ (hc.modulus_tendsto hp hd)⟩
  · obtain ⟨σ,c,φ,hφ,hq,hs,hm,ha⟩ := hl.ae_subsequence hp
    exact ⟨φ,_,hφ,Or.inr ⟨σ,c,rfl,fun i => hq (φ i),hs.comp hφ.tendsto_atTop,hm.comp hφ.tendsto_atTop⟩,ha⟩

theorem weak_input_modulus_ae {d : ℕ → ℕ} {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ}
    (hp : ∀ i, P i ≠ 0) (hw : Tendsto (fun i => zeroMeasure (d i) (P i)) atTop (𝓝 μ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z : ℂ,
      Tendsto (fun i => normalizedModulus (d (φ i)) (P (φ i)) (P (φ i)) z)
        atTop (𝓝 (exp (normalizedPotential μ z))) := by
  have hi n r : IntegrableOn (fun z => normalizedPotential (zeroMeasure (d n) (P n)) z -
      normalizedPotential μ z) (closedBall 0 r) :=
    (normalizedPotential_integrableOn _ r).sub (normalizedPotential_integrableOn _ r)
  obtain ⟨φ,hφ,ha⟩ := local_L1_subsequence_ae hi (fun r hr => normalized_potential_local_L1 hw hr)
  refine ⟨φ,hφ,?_⟩
  have he (n : ℕ) : ∀ᵐ z : ℂ, normalizedModulus (d n) (P n) (P n) z =
      exp (normalizedPotential (zeroMeasure (d n) (P n)) z) := by
    filter_upwards [normalizedModulus_ae (d n) (hp n) (hp n),inputNormalizedLog_eq_ae (d n) (P n) (hp n)]
      with z hz he
    simp [hz,he,logOffset]
  filter_upwards [ha, ae_all_iff.mpr he] with z hz h
  simpa only [h, Function.comp_def] using (Real.continuous_exp.tendsto _).comp hz

end ZeroEvolution
