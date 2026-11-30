/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactTaylorPhase
import ZeroEvolution.TightnessTaylorLimits

noncomputable section
open MeasureTheory Filter Metric Real Set Polynomial
open scoped Topology
namespace ZeroEvolution

private theorem ae_eval_ne_zero {P : ℂ[X]} (hp : P ≠ 0) :
    ∀ᵐ z : ℂ, P.eval z ≠ 0 := by
  have hr : ∀ᵐ z : ℂ, z ∉ P.roots.toFinset := by
    simpa only [ae_iff, not_not, Finset.setOf_mem] using P.roots.toFinset.finite_toSet.measure_zero (μ := volume)
  exact hr.mono fun z hz he => hz (by simpa using (mem_roots hp).mpr he)

theorem log_norm_poly_integrable (P : ℂ[X]) (R : ℝ) :
    IntegrableOn (fun z => log ‖P.eval z‖) (closedBall (0:ℂ) R) := by
  haveI : IsFiniteMeasure ((volume : Measure ℂ).restrict (closedBall 0 R)) := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall _ _).measure_lt_top.ne
  by_cases hp : P = 0
  · simp [hp, IntegrableOn]
  have hi : IntegrableOn (inputNormalizedLog 1 P P) (closedBall 0 R) :=
    ((normalizedPotential_integrableOn (zeroMeasure 1 P) R).add (integrable_const (logOffset 1 P P))).congr
      (ae_restrict_of_ae ((inputNormalizedLog_eq_ae 1 P hp).mono fun z hz => hz.symm))
  apply (hi.add (integrable_const (log (radialMahler P 1)))).congr
  exact ae_of_all _ fun z => by simp [inputNormalizedLog]

theorem log_max_integrable (A B : ℂ[X]) (R : ℝ) :
    IntegrableOn (fun z => log (max ‖A.eval z‖ ‖B.eval z‖)) (closedBall (0:ℂ) R) := by
  by_cases ha : A = 0
  · simpa [ha] using log_norm_poly_integrable B R
  by_cases hb : B = 0
  · simpa [hb] using log_norm_poly_integrable A R
  apply ((log_norm_poly_integrable A R).sup (log_norm_poly_integrable B R)).congr
  filter_upwards [ae_restrict_of_ae (ae_eval_ne_zero ha), ae_restrict_of_ae (ae_eval_ne_zero hb)] with z hA hB
  change max (log ‖A.eval z‖) (log ‖B.eval z‖) = _
  rcases le_total ‖A.eval z‖ ‖B.eval z‖ with h|h
  · simp [max_eq_right h, max_eq_right (log_le_log (norm_pos_iff.mpr hA) h)]
  · simp [max_eq_left h, max_eq_left (log_le_log (norm_pos_iff.mpr hB) h)]

private theorem taylorMaxHeight_integrable (N : ℕ) (P : ℂ[X]) (w : ℂ) (k : ℕ) (R : ℝ) :
    IntegrableOn (taylorMaxHeight N P w k) (closedBall (0:ℂ) R) := by
  haveI : IsFiniteMeasure ((volume : Measure ℂ).restrict (closedBall 0 R)) := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall _ _).measure_lt_top.ne
  exact ((log_max_integrable _ _ R).sub (integrable_const _)).div_const _

private theorem taylorMaxHeight_modulus (N : ℕ) {P : ℂ[X]} (hp : P ≠ 0) (w : ℂ) (k : ℕ) :
    ∀ᵐ z : ℂ, taylorMaxHeight N P w k z = log (max (normalizedModulus N P (taylorLow P w k) z)
      (normalizedModulus N P (X^k*taylorTail P w k) z)) := by
  let A := taylorLow P w k
  let B := X^k*taylorTail P w k
  have hT : taylor w P ≠ 0 := fun e => hp ((taylor_injective w) (by simpa using e))
  have hm := radialMahler_pos hp zero_lt_one
  filter_upwards [ae_eval_ne_zero hT] with z hz
  have ht : taylor w P = A+B := by simp [A,B,taylorLow]
  have hpos : 0 < max ‖A.eval z‖ ‖B.eval z‖ := by
    by_contra! e
    rw [ht,eval_add] at hz
    exact hz (by rw [norm_le_zero_iff.mp ((le_max_left ..).trans e), norm_le_zero_iff.mp ((le_max_right ..).trans e), add_zero])
  let f (s : ℝ) := (s/radialMahler P 1)^((N:ℝ)⁻¹)
  have he : max (f ‖A.eval z‖) (f ‖B.eval z‖) = f (max ‖A.eval z‖ ‖B.eval z‖) := by
    have hmono : MonotoneOn f (Ici 0) := fun x hx y _ hxy =>
      Real.rpow_le_rpow (div_nonneg hx hm.le) (div_le_div_of_nonneg_right hxy hm.le) (by positivity)
    rcases le_total ‖A.eval z‖ ‖B.eval z‖ with h | h
    · rw [max_eq_right h,max_eq_right (hmono (norm_nonneg _) (norm_nonneg _) h)]
    · rw [max_eq_left h,max_eq_left (hmono (norm_nonneg _) (norm_nonneg _) h)]
  change (log (max ‖A.eval z‖ ‖B.eval z‖)-log (radialMahler P 1))/N = log (max (f _) (f _))
  rw [he]
  dsimp only [f]
  rw [log_rpow (div_pos hpos hm), log_div hpos.ne' hm.ne']
  ring

/-- A common a.e. limit of the two Taylor moduli determines a finite
measure for their positive maximum. The Riesz measure is extracted from the
same normalized polynomials by scalar phase selection. -/
theorem taylor_maximum_has_measure_and_L1 {d : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hP : ∀ n, (P n).natDegree ≤ d n) (hd : Tendsto d atTop atTop) (w : ℂ) (k : ℕ → ℕ)
    {L H : ℂ → ℝ} (hL : ∀ᵐ z : ℂ, Tendsto (fun i => normalizedModulus (d i) (P i) (taylorLow (P i) w (k i)) z)
      atTop (𝓝 (L z))) (hH : ∀ᵐ z : ℂ, Tendsto (fun i => normalizedModulus (d i) (P i)
      (X^(k i)*taylorTail (P i) w (k i)) z) atTop (𝓝 (H z)))
    (hpos : ∀ᵐ z : ℂ, 0 < max (L z) (H z)) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ R ≥ 0,
      Tendsto (fun i => ∫ z in closedBall (0:ℂ) R, |taylorMaxHeight (d (φ i)) (P (φ i)) w (k (φ i)) z-(normalizedPotential η z+c)|) atTop (𝓝 0)) ∧
      ∀ᵐ z : ℂ, log (max (L z) (H z)) = normalizedPotential η z+c := by
  obtain ⟨η,c,φ,hφ,hlim⟩ := taylor_maximum_local_L1 hp hP hd w k
  have hI (i : ℕ) (R : ℝ) : IntegrableOn (fun z => taylorMaxHeight (d (φ i)) (P (φ i)) w (k (φ i)) z-
      (normalizedPotential η z+c)) (closedBall (0:ℂ) R) := by
    haveI : IsFiniteMeasure ((volume : Measure ℂ).restrict (closedBall 0 R)) := isFiniteMeasure_restrict.mpr
      (isCompact_closedBall _ _).measure_lt_top.ne
    exact (taylorMaxHeight_integrable _ _ _ _ _).sub ((normalizedPotential_integrableOn η R).add (integrable_const _))
  obtain ⟨θ,hθ,hAe⟩ := local_L1_subsequence_ae hI hlim
  refine ⟨η,c,φ,hφ,hlim,?_⟩
  filter_upwards [hL,hH,hpos,hAe,ae_all_iff.mpr (fun n => taylorMaxHeight_modulus (d n) (hp n) w (k n))]
    with z hl hh hz he hm
  have hlog := (Real.continuousAt_log hz.ne').tendsto.comp ((hl.max hh).comp (hφ.comp hθ).tendsto_atTop)
  apply tendsto_nhds_unique _ he
  apply hlog.congr (fun n => (hm _).symm)

theorem taylor_maximum_has_measure {d : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hP : ∀ n, (P n).natDegree ≤ d n) (hd : Tendsto d atTop atTop) (w : ℂ) (k : ℕ → ℕ)
    {L H : ℂ → ℝ} (hL : ∀ᵐ z : ℂ, Tendsto (fun i => normalizedModulus (d i) (P i) (taylorLow (P i) w (k i)) z)
      atTop (𝓝 (L z))) (hH : ∀ᵐ z : ℂ, Tendsto (fun i => normalizedModulus (d i) (P i)
      (X^(k i)*taylorTail (P i) w (k i)) z) atTop (𝓝 (H z)))
    (hpos : ∀ᵐ z : ℂ, 0 < max (L z) (H z)) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ), ∀ᵐ z : ℂ, log (max (L z) (H z)) = normalizedPotential η z+c := by
  obtain ⟨η,c,_,_,_,he⟩ := taylor_maximum_has_measure_and_L1 hp hP hd w k hL hH hpos
  exact ⟨η,c,he⟩

end ZeroEvolution
