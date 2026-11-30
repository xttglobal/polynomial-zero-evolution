/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessPolynomialCompactness
import ZeroEvolution.TaylorRecovery
import ZeroEvolution.CircleWitness
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open MeasureTheory Filter Set Polynomial Real
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

/-- All three Taylor truncations used in the cutting argument have bounded degree
and logarithmic normalization, with a constant depending only on the center. -/
theorem taylor_piece_bounds (P : ℂ[X]) (w : ℂ) (k : ℕ) (Q : ℂ[X])
    (hQ : Q = taylorLow P w k ∨ Q = taylorTail P w k ∨ Q = X^k*taylorTail P w k) :
    Q.natDegree ≤ P.natDegree ∧ ∀ N : ℕ, 0 < N → P.natDegree ≤ N → P ≠ 0 → Q ≠ 0 →
    logOffset N P Q ≤ log 4 + log 2 + log (1+‖w‖) := by
  let T := taylor w P
  have hcoeff (i : ℕ) : Q.coeff i = 0 ∨ ∃ j ≥ i, Q.coeff i = T.coeff j := by
    rcases hQ with he | he | he
    · rw [he, taylorLow_coeff]
      split_ifs
      · exact Or.inr ⟨i,le_rfl,rfl⟩
      · exact Or.inl rfl
    · right
      exact ⟨i+k, by omega, by rw [he,taylorTail_coeff]⟩
    · rw [he,coeff_X_pow_mul',taylorTail_coeff]
      split_ifs with hi
      · right
        exact ⟨i,le_rfl,by rw [Nat.sub_add_cancel hi]⟩
      · exact Or.inl rfl
  have hdeg : Q.natDegree ≤ P.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases hcoeff i with he | ⟨j,hj,he⟩
    · exact he
    · rw [he,coeff_eq_zero_of_natDegree_lt (by simpa [T] using hi.trans_le hj)]
  refine ⟨hdeg, ?_⟩
  intro N hn hN hp hq
  have hT : T ≠ 0 := by
    intro e
    have hh := congrArg leadingCoeff e
    simpa [T,leadingCoeff_taylor, hp] using hh
  have hM := radialMahler_pos hT zero_lt_one
  have hb := radialMahler_le_of_coeff_bound (P := Q) (hdeg.trans hN) zero_lt_one
    (B := 2^N * radialMahler T 1) (by positivity) (by
      intro i hi
      simp only [one_pow,mul_one]
      rcases hcoeff i with he | ⟨j, _, he⟩
      · rw [he,norm_zero]; positivity
      · rw [he]
        have hh := coeff_mul_pow_le_radialMahler T zero_lt_one j
        simp only [one_pow, mul_one] at hh
        apply hh.trans
        have hTdeg : T.natDegree ≤ N := by simpa [T] using hN
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hTdeg) hM.le)
  have hk : radialMahler T 1 ≤ 2^P.natDegree * radialMahler P (1+‖w‖) := by
    have he := radialMahler_pos hp (show 0 < 1+‖w‖ by positivity)
    apply radialMahler_le_of_sphere _ zero_lt_one (by positivity)
    intro z hz
    rw [show T = taylor w P from rfl, taylor_eval]
    exact eval_le_radialMahler _ (by positivity) ((norm_add_le _ _).trans (by rw [hz]))
  have hr : 1 ≤ 1+‖w‖ := by linarith [norm_nonneg w]
  have h₁ := log_le_log (radialMahler_pos hq zero_lt_one) hb
  have h₂ := log_le_log hM hk
  rw [← mul_assoc, ← mul_pow, show (2:ℝ)*2 = 4 by norm_num, log_mul (by positivity) hM.ne',
    log_pow] at h₁
  rw [log_mul (by positivity) (radialMahler_pos hp (zero_lt_one.trans_le hr)).ne',log_pow] at h₂
  have h₃ := log_growth_le hn hp hN hr
  rw [logOffset, div_le_iff₀ (by exact_mod_cast hn : 0 < (N : ℝ))]
  have hN' : (P.natDegree : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [mul_le_mul_of_nonneg_right hN' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem taylorLow_natDegree_le (P : ℂ[X]) (w : ℂ) (k : ℕ) : (taylorLow P w k).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [taylorLow_coeff, hi.not_gt]

/-- Weak compactified Taylor limits preserve the degree cap of the low part. -/
theorem taylorLow_limit_mass {n k : ℕ → ℕ} {P : ℕ → ℂ[X]} (w : ℂ)
    {σ : FiniteMeasure PoleSphere} {t : ℝ} (ht : Tendsto (fun i => (k i : ℝ)/n i) atTop (𝓝 t))
    (hs : Tendsto (fun i => compactifyPoles (zeroMeasure (n i) (taylorLow (P i) w (k i)))) atTop (𝓝 σ)) :
    ((finitePoles σ).mass : ℝ) ≤ t := by
  have he := (NNReal.tendsto_coe.mpr hs.mass)
  apply (show ((finitePoles σ).mass : ℝ) ≤ σ.mass by exact_mod_cast finitePoles_mass_le σ).trans
  apply le_of_tendsto_of_tendsto he ht
  filter_upwards with i
  simp only [compactifyPoles_mass,zeroMeasure_mass,NNReal.coe_div,NNReal.coe_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast taylorLow_natDegree_le (P i) w (k i)) (by positivity)

theorem zeroMeasure_X_pow_mul_atom (N k : ℕ) {Q : ℂ[X]} (hq : Q ≠ 0) :
    (k : ℝ≥0)/N ≤ zeroMeasure N (X^k*Q) {0} := by
  have hp : point 0 {0} = 1 := by
    change ((Measure.dirac (0:ℂ)) {0}).toNNReal = 1
    simp
  rw [zeroMeasure, FiniteMeasure.smul_apply, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hq),
    roots_pow, roots_X, counting_add, FiniteMeasure.coeFn_add, Pi.add_apply, counting_origin,
    FiniteMeasure.smul_apply, hp]
  simp only [smul_eq_mul, mul_one, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right bot_le) bot_le

/-- The k explicit zeros of the high part persist as an atom of its compactified
weak limit, even if other roots escape to infinity. The coordinate is centered at w. -/
theorem taylorHigh_limit_atom {n k : ℕ → ℕ} {P : ℕ → ℂ[X]} (w : ℂ)
    {σ : FiniteMeasure PoleSphere} {t : ℝ≥0}
    (ht : Tendsto (fun i => (k i : ℝ≥0)/n i) atTop (𝓝 t))
    (hn : ∀ᶠ i in atTop, taylorTail (P i) w (k i) ≠ 0)
    (hs : Tendsto (fun i => compactifyPoles
      (zeroMeasure (n i) (X^(k i)*taylorTail (P i) w (k i)))) atTop (𝓝 σ)) :
    t ≤ finitePoles σ {0} := by
  apply ENNReal.coe_le_coe.mp
  rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, finitePoles, FiniteMeasure.toMeasure_comap,
    includePole_openEmbedding.measurableEmbedding.comap_apply, image_singleton]
  apply le_trans _ (FiniteMeasure.limsup_measure_closed_le_of_tendsto hs (isClosed_singleton (x := includePole 0)))
  have hlim := (ENNReal.continuous_coe.tendsto t).comp ht
  rw [← hlim.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hn] with i hi
  have hpre : includePole ⁻¹' {includePole 0} = ({0} : Set ℂ) := by
    ext x
    exact includePole_openEmbedding.injective.eq_iff
  rw [compactifyPoles, FiniteMeasure.map_apply' _ includePole_openEmbedding.continuous.measurable.aemeasurable
    (measurableSet_singleton _), hpre]
  exact ENNReal.coe_le_coe.mpr (zeroMeasure_X_pow_mul_atom (n i) (k i) hi) |>.trans_eq
    (FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ _)

/-- The low part, high part, and the high part divided by its explicit zero
factor admit a simultaneous compactness or collapse alternative at any center. -/
theorem joint_taylor_compactness {d : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hd : ∀ n, (P n).natDegree ≤ d n) (hd₀ : ∀ᶠ n in atTop, 0 < d n) (k : ℕ → ℕ) (w : ℂ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ Q : ℕ → ℂ[X], (Q = (fun n => taylorLow (P n) w (k n)) ∨
        Q = (fun n => taylorTail (P n) w (k n)) ∨ Q = (fun n => X^(k n)*taylorTail (P n) w (k n))) →
        LocallyCollapses (d ∘ φ) (P ∘ φ) (Q ∘ φ) ∨ HasPolynomialLogLimit (d ∘ φ) (P ∘ φ) (Q ∘ φ) := by
  let L := fun n => taylorLow (P n) w (k n)
  let T := fun n => taylorTail (P n) w (k n)
  let H := fun n => X^(k n)*taylorTail (P n) w (k n)
  let Alt (Q : ℕ → ℂ[X]) (φ : ℕ → ℕ) :=
    LocallyCollapses (d ∘ φ) (P ∘ φ) (Q ∘ φ) ∨ HasPolynomialLogLimit (d ∘ φ) (P ∘ φ) (Q ∘ φ)
  have step (Q : ℕ → ℂ[X]) (hk : ∀ n, Q n = L n ∨ Q n = T n ∨ Q n = H n) (ψ : ℕ → ℕ)
      (hs : StrictMono ψ) : ∃ θ : ℕ → ℕ, StrictMono θ ∧ Alt Q (ψ ∘ θ) := by
    have hb n := taylor_piece_bounds (P (ψ n)) w (k (ψ n)) (Q (ψ n)) (hk (ψ n))
    exact extract_polynomial_alternative (d := d ∘ ψ) (P := P ∘ ψ) (Q := Q ∘ ψ)
      (fun n => hp _) (fun n => (hb n).1.trans (hd _)) (hs.tendsto_atTop.eventually hd₀)
      ((hs.tendsto_atTop.eventually hd₀).mono fun n hn hq =>
        (hb n).2 _ hn (hd _) (hp _) hq)
  obtain ⟨a,ha,al⟩ := step L (fun _ => Or.inl rfl) id strictMono_id
  obtain ⟨b,hb,bt⟩ := step T (fun _ => Or.inr (Or.inl rfl)) a ha
  obtain ⟨c,hc,ch⟩ := step H (fun _ => Or.inr (Or.inr rfl)) (a ∘ b) (ha.comp hb)
  refine ⟨(a ∘ b) ∘ c,(ha.comp hb).comp hc, ?_⟩
  intro Q hh
  rcases hh with rfl | rfl | rfl
  · exact polynomial_alternative_subsequence (d := d ∘ a) (P := P ∘ a) (Q := L ∘ a) (hb.comp hc) al
  · exact polynomial_alternative_subsequence (d := d ∘ (a ∘ b)) (P := P ∘ (a ∘ b)) (Q := T ∘ (a ∘ b)) hc bt
  · exact ch

end ZeroEvolution
