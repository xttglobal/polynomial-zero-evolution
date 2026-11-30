/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessTaylor
import ZeroEvolution.ContactPhaseLimit

noncomputable section
open MeasureTheory Metric Real Polynomial Set Filter
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

/-- Multiply just the high Taylor coefficients by a unit scalar. -/
def phasedTaylor (P : ℂ[X]) (w : ℂ) (k : ℕ) (ξ : ℂ) :=
  taylorLow P w k + C ξ * (X^k*taylorTail P w k)

theorem norm_coeff_phasedTaylor (P : ℂ[X]) (w : ℂ) (k i : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖(phasedTaylor P w k ξ).coeff i‖ = ‖(taylor w P).coeff i‖ := by
  simp only [phasedTaylor, coeff_add, coeff_C_mul, taylorLow_coeff, coeff_X_pow_mul', taylorTail_coeff]
  by_cases h : k ≤ i
  · simp [h, Nat.not_lt.mpr h, Nat.sub_add_cancel h, norm_mul, hξ]
  · simp [h, Nat.lt_of_not_ge h]

private theorem natDegree_le_of_coeff_norm {P Q : ℂ[X]} (h : ∀ i, ‖P.coeff i‖ = ‖Q.coeff i‖) :
    P.natDegree ≤ Q.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  apply norm_eq_zero.mp
  rw [h, coeff_eq_zero_of_natDegree_lt hi, norm_zero]

private theorem nonzero_of_coeff_norm {P Q : ℂ[X]} (h : ∀ i, ‖P.coeff i‖ = ‖Q.coeff i‖)
    (hq : Q ≠ 0) : P ≠ 0 := by
  rintro rfl
  apply hq
  ext i
  apply norm_eq_zero.mp
  simpa using (h i).symm

private theorem coeff_norm_log_comparison {N : ℕ} (hn : 0 < N) {P Q : ℂ[X]} (hp : P ≠ 0)
    (hQ : Q.natDegree ≤ N) (h : ∀ i, ‖P.coeff i‖ = ‖Q.coeff i‖) :
    log (radialMahler P 1) - log (radialMahler Q 1) ≤ N * (2*log 2) := by
  have hq := nonzero_of_coeff_norm (fun i => (h i).symm) hp
  have hM := radialMahler_pos hq zero_lt_one
  have hb := radialMahler_le_of_coeff_bound ((natDegree_le_of_coeff_norm h).trans hQ) zero_lt_one
    (B := 2^N*radialMahler Q 1) (by positivity) (by
      intro i _
      rw [h]
      exact (coeff_mul_pow_le_radialMahler Q zero_lt_one i).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hQ) hM.le))
  have hh := log_le_log (radialMahler_pos hp zero_lt_one) hb
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) hM.ne', log_pow] at hh
  linarith

private theorem taylor_log_comparison {N : ℕ} (hn : 0 < N) {P : ℂ[X]} (hp : P ≠ 0)
    (hP : P.natDegree ≤ N) (w : ℂ) :
    log (radialMahler (taylor w P) 1)-log (radialMahler P 1) ≤ N*(log 2+log (1+‖w‖)) := by
  have hT : taylor w P ≠ 0 := fun e => hp ((taylor_injective w) (by simpa using e))
  have hr : 1 ≤ 1+‖w‖ := by linarith [norm_nonneg w]
  have h := radialMahler_le_of_sphere (taylor w P) zero_lt_one
    (M := 2^P.natDegree*radialMahler P (1+‖w‖)) (mul_pos (by positivity) (radialMahler_pos hp (zero_lt_one.trans_le hr))) (by
      intro z hz
      rw [taylor_eval]
      exact eval_le_radialMahler _ (zero_lt_one.trans_le hr) ((norm_add_le _ _).trans (by rw [hz])))
  have hh := log_le_log (radialMahler_pos hT zero_lt_one) h
  rw [log_mul (by positivity) (radialMahler_pos hp (zero_lt_one.trans_le hr)).ne', log_pow] at hh
  have hg := log_growth_le hn hp hP hr
  have hd : (P.natDegree : ℝ) ≤ N := by exact_mod_cast hP
  nlinarith [mul_le_mul_of_nonneg_right hd (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

/-- The phased Taylor polynomials cannot collapse after the original normalization:
their coefficient norms equal those of the original translated polynomial. -/
theorem phasedTaylor_logOffset_abs {N : ℕ} (hn : 0 < N) {P : ℂ[X]} (hp : P ≠ 0)
    (hd : P.natDegree ≤ N) (w : ℂ) (k : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    |logOffset N P (phasedTaylor P w k ξ)| ≤ 3*log 2+log (1+‖w‖) := by
  let T := taylor w P
  let Q := phasedTaylor P w k ξ
  have hT : T ≠ 0 := fun e => hp ((taylor_injective w) (by simpa [T] using e))
  have hc := norm_coeff_phasedTaylor P w k (ξ := ξ)
  have he (i : ℕ) : ‖Q.coeff i‖ = ‖T.coeff i‖ := hc i hξ
  have hQ := nonzero_of_coeff_norm he hT
  have hD : T.natDegree ≤ N := by simpa [T] using hd
  have h₁ := coeff_norm_log_comparison hn hQ hD he
  have h₂ := coeff_norm_log_comparison hn hT ((natDegree_le_of_coeff_norm he).trans hD) (fun i => (he i).symm)
  have h₃ := taylor_log_comparison hn hp hd w
  have h₄ := taylor_log_comparison hn hT hD (-w)
  rw [show taylor (-w) T = P by simp [T, taylor_taylor], norm_neg] at h₄
  change log (radialMahler T 1) - _ ≤ _ at h₃
  change |(log (radialMahler Q 1)-log (radialMahler P 1))/(N:ℝ)| ≤ _
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [abs_div,abs_of_pos hN, div_le_iff₀ hN, abs_le]
  constructor <;> nlinarith

/-- The compactified zero measure and normalization of any choice of Taylor
phases have a common convergent subsequence, including their local log limits. -/
theorem phasedTaylor_profile {d : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hP : ∀ n, (P n).natDegree ≤ d n) (hd : Tendsto d atTop atTop)
    (w : ℂ) (k : ℕ → ℕ) {ξ : ℕ → ℂ} (hξ : ∀ n, ‖ξ n‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ HasPolynomialLogLimit (d ∘ φ) (P ∘ φ)
      (fun i => phasedTaylor (P (φ i)) w (k (φ i)) (ξ (φ i))) := by
  let Q (n : ℕ) := phasedTaylor (P n) w (k n) (ξ n)
  have hT (n : ℕ) : taylor w (P n) ≠ 0 := fun e => hp n ((taylor_injective w) (by simpa using e))
  have hQ (n : ℕ) : Q n ≠ 0 := nonzero_of_coeff_norm
    (fun i => norm_coeff_phasedTaylor _ _ _ i (hξ n)) (hT n)
  have hD (n : ℕ) : (Q n).natDegree ≤ d n :=
    (natDegree_le_of_coeff_norm (fun i => norm_coeff_phasedTaylor _ _ _ i (hξ n))).trans
      (by simpa using hP n)
  let μ (n : ℕ) := zeroMeasure (d n) (Q n)
  have hm (n : ℕ) : (μ n).mass ≤ 1 := by
    by_cases hn : d n = 0
    · simp [μ, hn]
    · change (zeroMeasure (d n) (Q n)).mass ≤ 1
      rw [zeroMeasure_mass, div_le_one (by positivity)]
      exact_mod_cast hD n
  obtain ⟨σ,ψ,hψ,hs⟩ := sphere_measure_subsequence hm
  let A := 3*log 2+log (1+‖w‖)
  have hI : ∀ᶠ n in atTop, logOffset (d (ψ n)) (P (ψ n)) (Q (ψ n)) ∈ Icc (-A) A := by
    filter_upwards [(hd.comp hψ.tendsto_atTop).eventually_gt_atTop 0] with n hn
    exact abs_le.mp (phasedTaylor_logOffset_abs hn (hp _) (hP _) w _ (hξ _))
  obtain ⟨c,_,θ,hθ,hc⟩ := isCompact_Icc.tendsto_subseq' hI.frequently
  let φ := ψ ∘ θ
  have hw : Tendsto (fun i => compactifyPoles (μ (φ i))) atTop (𝓝 σ) := hs.comp hθ.tendsto_atTop
  refine ⟨φ,hψ.comp hθ,σ,c,fun i => hQ _,hc,hw,fun R hR => ?_⟩
  apply inputNormalizedLog_local_L1_of_potentials (fun i => hQ (φ i)) _ hc hR
  exact fun r hr => compactified_potential_local_L1 hw hr

/-- Log of the larger Taylor modulus, with the common input normalization. -/
def taylorMaxHeight (N : ℕ) (P : ℂ[X]) (w : ℂ) (k : ℕ) (z : ℂ) :=
  (log (max ‖(taylorLow P w k).eval z‖ ‖(X^k*taylorTail P w k).eval z‖) -
    log (radialMahler P 1))/N

/-- The maximum of the Taylor heights has a finite-measure potential
as a local L¹ subsequential limit. A single sequence of phased polynomials
represents this maximum simultaneously on all compact disks. -/
theorem taylor_maximum_local_L1 {d : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hP : ∀ n, (P n).natDegree ≤ d n) (hd : Tendsto d atTop atTop) (w : ℂ) (k : ℕ → ℕ) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ R ≥ 0,
      Tendsto (fun i => ∫ z in closedBall (0:ℂ) R,
        |taylorMaxHeight (d (φ i)) (P (φ i)) w (k (φ i)) z - (normalizedPotential η z+c)|)
      atTop (𝓝 0) := by
  let A (n : ℕ) (z : ℂ) := (taylorLow (P n) w (k n)).eval z
  let B (n : ℕ) (z : ℂ) := (X^(k n)*taylorTail (P n) w (k n)).eval z
  obtain ⟨θ,_,hb⟩ := exists_phases_local_log_max (A := A) (B := B)
    (fun n => Polynomial.continuous _ |>.measurable) (fun n => Polynomial.continuous _ |>.measurable) hd
  let ξ (n : ℕ) := circleMap 0 1 (θ n)
  have hξ (n : ℕ) : ‖ξ n‖ = 1 := by simp [ξ]
  obtain ⟨φ,hφ,σ,c,hq,_,_,hl⟩ := phasedTaylor_profile hp hP hd w k hξ
  let Q (n : ℕ) := phasedTaylor (P n) w (k n) (ξ n)
  let F (n : ℕ) (z : ℂ) := |log ‖A n z+B n z*ξ n‖ - log (max ‖A n z‖ ‖B n z‖)|
  let U := fun z => normalizedPotential (finitePoles σ) z+c
  have he (n : ℕ) (z : ℂ) : (Q n).eval z = A n z+B n z*ξ n := by simp [Q,phasedTaylor,A,B,mul_comm]
  refine ⟨finitePoles σ,c,φ,hφ,fun R hR => ?_⟩
  let S := closedBall (0:ℂ) R
  haveI : IsFiniteMeasure ((volume : Measure ℂ).restrict S) := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hlim := ((hb R).2.comp hφ.tendsto_atTop).add (hl R hR)
  rw [add_zero] at hlim
  apply squeeze_zero' (.of_forall (fun i => integral_nonneg fun z => abs_nonneg _)) _ hlim
  filter_upwards [hφ.tendsto_atTop.eventually (hb R).1] with i hi
  let n := φ i
  have hir : IntegrableOn (fun z => F n z/(d n:ℝ)) S := hi.div_const _
  have hu := (normalizedPotential_integrableOn (finitePoles σ) R).add (integrable_const c)
  have hqI : IntegrableOn (inputNormalizedLog (d n) (P n) (Q n)) S := by
    apply ((normalizedPotential_integrableOn (zeroMeasure (d n) (Q n)) R).add (integrable_const (logOffset (d n) (P n) (Q n)))).congr
    exact ae_restrict_of_ae ((inputNormalizedLog_eq_ae (d n) (P n) (Q := Q n) (hq i)).mono fun z hz => hz.symm)
  have hdiff : IntegrableOn (fun z => |inputNormalizedLog (d n) (P n) (Q n) z-U z|) S := (hqI.sub hu).abs
  have hI := hir.add hdiff
  change (∫ z in S, |taylorMaxHeight (d n) (P n) w (k n) z-U z|) ≤
    (∫ z in S, F n z)/(d n:ℝ) + ∫ z in S, |inputNormalizedLog (d n) (P n) (Q n) z-U z|
  rw [← integral_div, ← integral_add hir hdiff]
  apply integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) hI
  apply ae_of_all
  intro z
  have hf : |taylorMaxHeight (d n) (P n) w (k n) z-inputNormalizedLog (d n) (P n) (Q n) z| = F n z/(d n:ℝ) := by
    rw [taylorMaxHeight,inputNormalizedLog,he,← sub_div, sub_sub_sub_cancel_right,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (d n) : 0 ≤ (d n:ℝ)),abs_sub_comm]
  simpa only [Pi.add_apply,Pi.sub_apply, ← hf] using
    (abs_sub_le (taylorMaxHeight (d n) (P n) w (k n) z) (inputNormalizedLog (d n) (P n) (Q n) z) (U z))

end ZeroEvolution
