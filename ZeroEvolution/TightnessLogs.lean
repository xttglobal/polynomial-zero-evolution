/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessOffsets
import ZeroEvolution.NormalizedPotential

noncomputable section
open Polynomial MeasureTheory Set Filter Metric Real
open scoped Topology
namespace ZeroEvolution

/-- The logarithm after applying the initial polynomial's multiplicative normalization. -/
def inputNormalizedLog (N : ℕ) (P Q : ℂ[X]) (z : ℂ) :=
  (log ‖Q.eval z‖ - log (radialMahler P 1)) / N

theorem inputNormalizedLog_eq_ae (N : ℕ) (P : ℂ[X]) {Q : ℂ[X]} (hq : Q ≠ 0) :
    ∀ᵐ z : ℂ, inputNormalizedLog N P Q z =
      normalizedPotential (zeroMeasure N Q) z + logOffset N P Q := by
  have hprod : ∀ x ∈ Q.roots.map (fun a => max 1 ‖a‖), x ≠ 0 := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (lt_max_of_lt_left zero_lt_one).ne'
  have hh : log (radialMahler Q 1) = log ‖Q.leadingCoeff‖ +
      (Q.roots.map (fun a => log (max 1 ‖a‖))).sum := by
    rw [radialMahler_product _ zero_lt_one, log_mul (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hq))
      (Multiset.prod_ne_zero (fun h => hprod 0 h rfl)), log_multiset_prod hprod, Multiset.map_map]
    rfl
  filter_upwards [polynomialPotential_ae N Q hq] with z hz
  rw [inputNormalizedLog, normalizedPotential, hz, logOffset, hh]
  ring

theorem normalizedPotential_integrableOn (ν : FiniteMeasure ℂ) (R : ℝ) :
    IntegrableOn (normalizedPotential ν) (closedBall 0 R) := by
  let D : Set ℂ := closedBall 0 R
  let T (z : ℂ) := ∫ b, truncatedLogKernel 1 z b ∂(ν : Measure ℂ)
  have ht : IntegrableOn T D := truncated_potential_integrableOn zero_lt_one le_rfl _
  have he := (truncated_potential_error (ν : Measure ℂ) zero_lt_one le_rfl D).1
  change IntegrableOn (fun z => |T z - normalizedPotential ν z|) D at he
  have hm : Measurable (fun p : ℂ × ℂ => log ‖p.1-p.2‖ - log (max 1 ‖p.2‖)) := by fun_prop
  apply (ht.abs.add he).mono' (hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
  filter_upwards with z
  change ‖normalizedPotential ν z‖ ≤ |T z| + |T z - normalizedPotential ν z|
  have hd := abs_sub_le (normalizedPotential ν z) (T z) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at hd
  simpa [Real.norm_eq_abs, add_comm] using hd

/-- After a weak limit and a convergent scalar have been selected, the
output logarithms converge in L¹ on each disk with the input normalization. -/
theorem inputNormalizedLog_local_L1_of_potentials {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ} {c : ℝ}
    (hq : ∀ n, Q n ≠ 0) (hpot : ∀ R ≥ 0, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) R,
      |normalizedPotential (zeroMeasure (d n) (Q n)) z - normalizedPotential η z|) atTop (𝓝 0))
    (hscalar : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ z in closedBall (0 : ℂ) R,
      |inputNormalizedLog (d n) (P n) (Q n) z - (normalizedPotential η z + c)|) atTop (𝓝 0) := by
  let D : Set ℂ := closedBall 0 R
  let U (n : ℕ) := normalizedPotential (zeroMeasure (d n) (Q n))
  let C (n : ℕ) := logOffset (d n) (P n) (Q n)
  haveI : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
  have hlim := hpot R hR
  have hoff : Tendsto (fun n => volume.real D * |C n - c|) atTop (𝓝 0) := by
    simpa using (hscalar.sub_const c).abs.const_mul (volume.real D)
  have ht := hlim.add hoff
  simp only [add_zero] at ht
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) _ ht
  intro n
  have hI : IntegrableOn (fun z => |U n z - normalizedPotential η z|) D :=
    ((normalizedPotential_integrableOn _ R).sub (normalizedPotential_integrableOn _ R)).abs
  calc
    _ ≤ ∫ z in D, |U n z - normalizedPotential η z| + |C n - c| := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (hI.add (integrable_const _))
      filter_upwards [ae_restrict_of_ae (inputNormalizedLog_eq_ae (d n) (P n) (hq n))] with z hz
      rw [hz]
      change |U n z + C n - (normalizedPotential η z+c)| ≤ _
      rw [show U n z + C n - (normalizedPotential η z+c) =
        (U n z - normalizedPotential η z)+(C n-c) by ring]
      exact abs_add_le ..
    _ = _ := by
      rw [integral_add hI (integrable_const _), setIntegral_const, smul_eq_mul]

theorem inputNormalizedLog_local_L1 {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ} {c : ℝ}
    (hq : ∀ n, Q n ≠ 0) (hmeas : Tendsto (fun n => zeroMeasure (d n) (Q n)) atTop (𝓝 η))
    (hscalar : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ z in closedBall (0 : ℂ) R,
      |inputNormalizedLog (d n) (P n) (Q n) z - (normalizedPotential η z + c)|) atTop (𝓝 0) :=
  inputNormalizedLog_local_L1_of_potentials hq (fun _ hr => normalized_potential_local_L1 hmeas hr) hscalar hR

/-- Simultaneous weak compactness of the output zero measures and local L¹
compactness of the normalized polynomial logarithms. -/
theorem output_subsequence {P Q : ℕ → ℂ[X]} (hq : ∀ n, Q n ≠ 0)
    (hcomp : IsCompact (closure (range (fun n => zeroMeasure n (Q n)))))
    {A B : ℝ} (hbound : ∀ᶠ n in atTop, logOffset n (P n) (Q n) ∈ Icc A B) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun i => zeroMeasure (φ i) (Q (φ i))) atTop (𝓝 η) ∧
      ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0 : ℂ) R,
        |inputNormalizedLog (φ i) (P (φ i)) (Q (φ i)) z - (normalizedPotential η z + c)|)
        atTop (𝓝 0) := by
  obtain ⟨η, ψ, hψ, hweak⟩ := finiteMeasure_subsequence hcomp
  obtain ⟨c, _, σ, hσ, hc⟩ := isCompact_Icc.tendsto_subseq'
    ((hψ.tendsto_atTop.eventually hbound).frequently)
  have hμ := hweak.comp hσ.tendsto_atTop
  exact ⟨η,c,ψ ∘ σ,hψ.comp hσ,hμ,fun _ hr =>
    inputNormalizedLog_local_L1 (fun i => hq (ψ (σ i))) hμ hc hr⟩

theorem Prepares.heat_log_subsequence {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (τ : ℂ) : ∃ (η : FiniteMeasure ℂ) (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun i => zeroMeasure (φ i) (heat (φ i) τ (P (φ i)))) atTop (𝓝 η) ∧
      ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0 : ℂ) R,
        |inputNormalizedLog (φ i) (P (φ i)) (heat (φ i) τ (P (φ i))) z - (normalizedPotential η z+c)|)
        atTop (𝓝 0) := by
  let b := max 1 (sqrt ‖τ‖)
  have hb : 0 < b := lt_max_of_lt_left zero_lt_one
  have ht : ‖τ‖ ≤ b^2 := by
    calc ‖τ‖ = (sqrt ‖τ‖)^2 := (sq_sqrt (norm_nonneg _)).symm
         _ ≤ _ := by gcongr; exact le_max_right ..
  apply output_subsequence (P := P) (Q := fun n => heat n τ (P n)) (fun n => heat_ne_zero n (hp.1 n).1 τ) (hp.heat_compact_closure τ)
    (A := -(2*log 2+log (1+b))) (B := 2*log 2+log (1+b))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact abs_le.mp (heat_logOffset_abs_le hn (hp.1 n).1 (hp.1 n).2.le τ hb ht)

theorem Prepares.derivative_log_subsequence {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : t < 1)
    (hk₀ : Tendsto (fun n => (k n : ℝ)/n) atTop (𝓝 t)) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun i => zeroMeasure (φ i) (macDerivative (k (φ i)) (P (φ i)))) atTop (𝓝 η) ∧
      ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0 : ℂ) R,
        |inputNormalizedLog (φ i) (P (φ i)) (macDerivative (k (φ i)) (P (φ i))) z -
          (normalizedPotential η z+c)|) atTop (𝓝 0) := by
  obtain ⟨A,B,hB⟩ := hp.derivative_offsets_bounded k hk ht hk₀
  exact output_subsequence (P := P) (Q := fun n => macDerivative (k n) (P n)) (fun n => macDerivative_ne_zero_of_le (hp.1 n).1 (hp.1 n).2 (hk n))
    (hp.derivative_compact_closure k hk) hB

end ZeroEvolution
