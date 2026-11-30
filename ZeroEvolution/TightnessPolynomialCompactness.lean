/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessSphereL1
import ZeroEvolution.TightnessLogs

noncomputable section
open Polynomial MeasureTheory Filter Set Metric Real
open scoped Topology NNReal
namespace ZeroEvolution

/-- Uniform local collapse of normalized polynomial moduli on the logarithmic scale.
This formulation includes identically zero polynomial pieces. -/
def LocallyCollapses (d : ℕ → ℕ) (P Q : ℕ → ℂ[X]) : Prop :=
  ∀ R H : ℝ, ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
    ‖(Q n).eval z‖ ≤ exp (d n * H) * radialMahler (P n) 1

theorem offset_disk_upper {N : ℕ} (hn : 0 < N) {P Q : ℂ[X]} (hp : P ≠ 0)
    (hq : Q ≠ 0) (hd : Q.natDegree ≤ N) {r : ℝ} (hr : 1 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖Q.eval z‖ ≤ exp (N*(logOffset N P Q + log 2 + log r)) * radialMahler P 1 := by
  have hr₀ := zero_lt_one.trans_le hr
  apply (eval_le_radialMahler _ hr₀ hz).trans
  apply (log_le_log_iff (mul_pos (by positivity) (radialMahler_pos hq hr₀))
    (mul_pos (exp_pos _) (radialMahler_pos hp zero_lt_one))).mp
  rw [log_mul (by positivity) (radialMahler_pos hq hr₀).ne', log_pow,
    log_mul (exp_pos _).ne' (radialMahler_pos hp zero_lt_one).ne', log_exp]
  have hg := log_growth_le hn hq hd hr
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : N * logOffset N P Q = log (radialMahler Q 1)-log (radialMahler P 1) := by
    unfold logOffset
    field_simp
  have hd' : (Q.natDegree : ℝ) ≤ N := by exact_mod_cast hd
  nlinarith [mul_le_mul_of_nonneg_right hd' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

/-- Polynomial compactness after arbitrary input normalization. For the noncollapsed
branch, the finite planar part of the limiting zero measure represents the potential;
zeros escaping to infinity contribute only to the scalar normalization.
The statement takes an arbitrary initial degree schedule, so it applies verbatim
after passage to any subsequence. -/
theorem polynomial_compact_or_collapse {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hd : ∀ n, (Q n).natDegree ≤ d n) (hd₀ : ∀ᶠ n in atTop, 0 < d n)
    {B : ℝ} (hB : ∀ᶠ n in atTop, Q n ≠ 0 → logOffset (d n) (P n) (Q n) ≤ B) :
    LocallyCollapses d P Q ∨
    ∃ (σ : FiniteMeasure PoleSphere) (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Q (φ i) ≠ 0) ∧
      Tendsto (fun i => logOffset (d (φ i)) (P (φ i)) (Q (φ i))) atTop (𝓝 c) ∧
      Tendsto (fun i => compactifyPoles (zeroMeasure (d (φ i)) (Q (φ i)))) atTop (𝓝 σ) ∧
      ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0 : ℂ) R,
        |inputNormalizedLog (d (φ i)) (P (φ i)) (Q (φ i)) z - (normalizedPotential (finitePoles σ) z+c)|)
        atTop (𝓝 0) := by
  let a (n : ℕ) := logOffset (d n) (P n) (Q n)
  by_cases h : ∃ A : ℝ, ∃ᶠ n in atTop, Q n ≠ 0 ∧ A ≤ a n
  · right
    obtain ⟨A, hA⟩ := h
    obtain ⟨ψ, hψ, hgood⟩ := extraction_of_frequently_atTop hA
    let μ (n : ℕ) := zeroMeasure (d n) (Q n)
    have hm (n : ℕ) : (μ n).mass ≤ 1 := by
      by_cases hn : d n = 0
      · simp [μ, hn]
      · change (zeroMeasure (d n) (Q n)).mass ≤ 1
        rw [zeroMeasure_mass, div_le_one (by positivity)]
        exact_mod_cast hd n
    obtain ⟨σ, ξ, hξ, hmeas⟩ := sphere_measure_subsequence (ν := μ ∘ ψ) (fun n => hm (ψ n))
    have hsub := hψ.comp hξ
    have hAb : ∀ᶠ n in atTop, a ((ψ ∘ ξ) n) ∈ Icc A B := by
      filter_upwards [hsub.tendsto_atTop.eventually hB] with n hn
      exact ⟨(hgood (ξ n)).2, hn (hgood (ξ n)).1⟩
    obtain ⟨c, _, θ, hθ, hscalar⟩ := isCompact_Icc.tendsto_subseq' hAb.frequently
    let φ := (ψ ∘ ξ) ∘ θ
    have hφ : StrictMono φ := hsub.comp hθ
    have hw : Tendsto (fun i => compactifyPoles (μ (φ i))) atTop (𝓝 σ) := hmeas.comp hθ.tendsto_atTop
    refine ⟨σ,c,φ,hφ,fun i => (hgood (ξ (θ i))).1,hscalar,hw, fun R hr => ?_⟩
    apply inputNormalizedLog_local_L1_of_potentials (fun i => (hgood (ξ (θ i))).1) _ hscalar hr
    exact fun r hr' => compactified_potential_local_L1 hw hr'
  · left
    intro R H
    let r := max 1 R
    have hr : 1 ≤ r := le_max_left ..
    have he : ∀ᶠ n in atTop, ¬ (Q n ≠ 0 ∧ H-log 2-log r ≤ a n) :=
      not_frequently.mp (fun hf => h ⟨_,hf⟩)
    filter_upwards [he,hd₀] with n hn hN
    intro z hz
    by_cases hq : Q n = 0
    · rw [hq, eval_zero, norm_zero]
      exact mul_nonneg (exp_nonneg _) (radialMahler_pos (hp n) zero_lt_one).le
    have hc : a n < H-log 2-log r := lt_of_not_ge (fun e => hn ⟨hq,e⟩)
    apply (offset_disk_upper hN (hp n) hq (hd n) hr (hz.trans (le_max_right ..))).trans
    apply mul_le_mul_of_nonneg_right _ (radialMahler_pos (hp n) zero_lt_one).le
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change a n + log 2 + log r ≤ H
    linarith

/-- The two possible behaviors on one already selected subsequence. -/
def HasPolynomialLogLimit (d : ℕ → ℕ) (P Q : ℕ → ℂ[X]) : Prop :=
  ∃ (σ : FiniteMeasure PoleSphere) (c : ℝ), (∀ i, Q i ≠ 0) ∧
    Tendsto (fun i => logOffset (d i) (P i) (Q i)) atTop (𝓝 c) ∧
    Tendsto (fun i => compactifyPoles (zeroMeasure (d i) (Q i))) atTop (𝓝 σ) ∧
    ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0 : ℂ) R,
      |inputNormalizedLog (d i) (P i) (Q i) z - (normalizedPotential (finitePoles σ) z + c)|)
      atTop (𝓝 0)

theorem polynomial_alternative_subsequence {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (h : LocallyCollapses d P Q ∨ HasPolynomialLogLimit d P Q) :
    LocallyCollapses (d ∘ φ) (P ∘ φ) (Q ∘ φ) ∨ HasPolynomialLogLimit (d ∘ φ) (P ∘ φ) (Q ∘ φ) := by
  rcases h with hl | ⟨σ,c,hq,ho,hm,hl⟩
  · exact Or.inl (fun R H => hφ.tendsto_atTop.eventually (hl R H))
  · exact Or.inr ⟨σ,c,fun i => hq (φ i),ho.comp hφ.tendsto_atTop,hm.comp hφ.tendsto_atTop,
      fun R hr => (hl R hr).comp hφ.tendsto_atTop⟩

theorem extract_polynomial_alternative {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hd : ∀ n, (Q n).natDegree ≤ d n) (hd₀ : ∀ᶠ n in atTop, 0 < d n)
    {B : ℝ} (hB : ∀ᶠ n in atTop, Q n ≠ 0 → logOffset (d n) (P n) (Q n) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (LocallyCollapses (d ∘ φ) (P ∘ φ) (Q ∘ φ) ∨
      HasPolynomialLogLimit (d ∘ φ) (P ∘ φ) (Q ∘ φ)) := by
  rcases polynomial_compact_or_collapse hp hd hd₀ hB with hc | ⟨σ,c,φ,hφ,hq,ho,hm,hl⟩
  · exact ⟨id,strictMono_id,Or.inl hc⟩
  · exact ⟨φ,hφ,Or.inr ⟨σ,c,hq,ho,hm,hl⟩⟩

end ZeroEvolution
