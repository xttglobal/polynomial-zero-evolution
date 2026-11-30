/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessMeans

noncomputable section
open Polynomial MeasureTheory Filter Set Real Finset
open scoped Topology
namespace ZeroEvolution

theorem radialMahler_le_of_coeff_bound {P : ℂ[X]} {N : ℕ} (h : P.natDegree ≤ N) {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (he : ∀ i ≤ P.natDegree, ‖P.coeff i‖ * r^i ≤ B) :
    radialMahler P r ≤ 2^N*B := by
  apply (radialMahler_le_sum_coeff _ hr).trans
  calc
    _ ≤ (range (P.natDegree+1)).card • B :=
      sum_le_card_nsmul _ _ B (fun i hi => he i (by simpa using hi))
    _ ≤ _ := by
      rw [card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_succ h).trans N.lt_two_pow_self) hB

theorem macDerivative_ne_zero_of_le {N k : ℕ} {P : ℂ[X]} (hp : P ≠ 0)
    (hN : P.natDegree = N) (hk : k ≤ N) : macDerivative k P ≠ 0 := by
  intro he
  have h := macDerivative_coeff P (N-k) k
  rw [he, coeff_zero, Nat.sub_add_cancel hk, ← hN, coeff_natDegree] at h
  exact (mul_ne_zero (by exact_mod_cast (Nat.choose_pos (by simpa [hN] using hk)).ne') (leadingCoeff_ne_zero.mpr hp)) h.symm

theorem radialMahler_derivative_one (P : ℂ[X]) {k : ℕ} (hk : k ≤ P.natDegree) :
    radialMahler (macDerivative k P) 1 ≤ 8^P.natDegree * radialMahler P 1 := by
  let N := P.natDegree
  have hm : 0 ≤ radialMahler P 1 := by simp [radialMahler, mahlerMeasure_nonneg]
  have h := radialMahler_le_of_coeff_bound (P := macDerivative k P) (N := N)
    (by simp [N, macDerivative_natDegree]) (r := 1) zero_lt_one
    (B := 2^N*(2^N * radialMahler P 1)) (by positivity) (by
      intro i hi
      rw [macDerivative_natDegree] at hi
      have hik : i+k ≤ N := by dsimp [N]; omega
      have hch : ((i+k).choose k : ℝ) ≤ 2^N := by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hik)
      have hcoeff := coeff_mul_pow_le_radialMahler P zero_lt_one (i+k)
      simp only [one_pow, mul_one] at hcoeff
      simpa only [one_pow, mul_one, macDerivative_coeff, norm_mul, Complex.norm_natCast] using
        mul_le_mul hch hcoeff (norm_nonneg _) (by positivity))
  calc _ ≤ _ := h
       _ = _ := by rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]; norm_num [N]

private theorem radialMahler_derivative_split (P : ℂ[X]) (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    radialMahler P r ≤ 4^P.natDegree * r^k *
      max (radialMahler P 1) (radialMahler (macDerivative k P) r) := by
  let Q := macDerivative k P
  let M := max (radialMahler P 1) (radialMahler Q r)
  have hr₀ := zero_lt_one.trans_le hr
  have hM₀ : 0 ≤ M :=
    (show 0 ≤ radialMahler P 1 by simp [radialMahler, mahlerMeasure_nonneg]).trans (le_max_left ..)
  have h := radialMahler_le_of_coeff_bound (P := P) le_rfl hr₀
    (B := 2^P.natDegree * M * r^k) (by positivity) (by
      intro i hi
      by_cases hik : i < k
      · have hc := coeff_mul_pow_le_radialMahler P zero_lt_one i
        simp only [one_pow, mul_one] at hc
        apply mul_le_mul _ (pow_le_pow_right₀ hr hik.le) (pow_nonneg hr₀.le _) (by positivity)
        exact hc.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
      · have hki : k ≤ i := le_of_not_gt hik
        have he : Q.coeff (i-k) = (i.choose k : ℂ)*P.coeff i := by
          simpa [Q, Nat.sub_add_cancel hki] using macDerivative_coeff P (i-k) k
        have hch : 1 ≤ (i.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hki
        have hder : ‖P.coeff i‖ ≤ ‖Q.coeff (i-k)‖ := by
          rw [he, norm_mul, Complex.norm_natCast]
          exact le_mul_of_one_le_left (norm_nonneg _) hch
        have hdeg : Q.natDegree ≤ P.natDegree := by simp [Q, macDerivative_natDegree]
        calc
          _ = ‖P.coeff i‖ * r^(i-k) * r^k := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hki]
          _ ≤ ‖Q.coeff (i-k)‖ * r^(i-k) * r^k := by gcongr
          _ ≤ (2^Q.natDegree * radialMahler Q r) * r^k := by
            exact mul_le_mul_of_nonneg_right (coeff_mul_pow_le_radialMahler Q hr₀ _) (pow_nonneg hr₀.le _)
          _ ≤ _ := by
            have hm : 0 ≤ radialMahler Q r := mul_nonneg (pow_nonneg hr₀.le _) (mahlerMeasure_nonneg _)
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr₀.le _)
            exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hdeg) (le_max_right ..) hm (by positivity))
  apply h.trans_eq
  rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
  ring

/-- A finite, moment-free transfer inequality for every derivative order. -/
theorem radialMean_derivative_lower {N k : ℕ} (hN : 0 < N) {P : ℂ[X]} (hp : P.natDegree = N)
    (hk : k ≤ N) {r : ℝ} (hr : 1 ≤ r) :
    radialMean (zeroMeasure N P) r - (k : ℝ)/N*log r - (log 4+log 8) ≤
      radialMean (zeroMeasure N (macDerivative k P)) r := by
  let Q := macDerivative k P
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp₀ : P ≠ 0 := fun e => hN.ne' (by simpa [e] using hp.symm)
  have hq₀ : Q ≠ 0 := macDerivative_ne_zero_of_le hp₀ hp hk
  have hr₀ := zero_lt_one.trans_le hr
  have hm₁ := radialMahler_pos hp₀ zero_lt_one
  have hq₁ := radialMahler_pos hq₀ zero_lt_one
  have hqr := radialMahler_pos hq₀ hr₀
  have hbase := log_le_log hq₁ (radialMahler_derivative_one P (by simpa [hp] using hk))
  rw [log_mul (by positivity) hm₁.ne', log_pow, hp] at hbase
  have hg := log_le_log (radialMahler_pos hp₀ hr₀) (radialMahler_derivative_split P k hr)
  rw [log_mul (by positivity) (lt_max_of_lt_left hm₁).ne', log_mul (by positivity) (pow_ne_zero _ hr₀.ne'),
    log_pow, log_pow, hp] at hg
  have hpos : 0 ≤ radialMean (zeroMeasure N Q) r := integral_nonneg (fun a => (radial_kernel_range hr a).1)
  rw [radialMean_zeroMeasure _ hq₀ hr] at hpos
  have hcomp := (le_div_iff₀ hn).mp hpos
  simp only [zero_mul] at hcomp
  have h₈ : 0 ≤ (N : ℝ)*log 8 := by positivity
  change radialMean (zeroMeasure N P) r - _ - _ ≤ radialMean (zeroMeasure N Q) r
  rw [radialMean_zeroMeasure _ hp₀ hr, radialMean_zeroMeasure _ hq₀ hr]
  apply (le_div_iff₀ hn).mpr
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn.ne', mul_right_comm _ (log r), div_mul_cancel₀ _ hn.ne']
  change _ ≤ _ + log (max (radialMahler P 1) (radialMahler Q r)) at hg
  rcases le_total (radialMahler P 1) (radialMahler Q r) with he | he
  · rw [max_eq_right he] at hg
    linarith
  · rw [max_eq_left he] at hg
    linarith

/-- Uniform tightness for every schedule of macroscopic derivatives. The
fraction of derivatives may oscillate arbitrarily between zero and one. -/
theorem Prepares.derivative_tight {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    IsTightMeasureSet (Set.range (fun n => (zeroMeasure n (macDerivative (k n) (P n)) : Measure ℂ))) := by
  apply tight_of_radialMean
  intro ε hε
  let C := log 4+log 8
  have hsl := circle_mean_mass μ
  rw [hp.mass_eq_one, NNReal.coe_one] at hsl
  have hlarge := hsl.eventually_const_lt (show 1-ε/2 < 1 by linarith)
  have hlog := tendsto_log_atTop.eventually_ge_atTop ((C+1)/(ε/2))
  obtain ⟨r, h, hr, hl⟩ := (hlarge.and ((eventually_gt_atTop (1:ℝ)).and hlog)).exists
  have hl₁ : C+1 ≤ log r*(ε/2) := (div_le_iff₀ (by linarith)).mp hl
  change 1-ε/2 < radialMean μ r / log r at h
  rw [lt_div_iff₀ (log_pos hr)] at h
  refine ⟨r, hr, ?_⟩
  have hin := weak_circle_means hp.2 0 (zero_lt_one.trans hr)
  change Tendsto (fun n => radialMean (zeroMeasure n (P n)) r) atTop (𝓝 (radialMean μ r)) at hin
  filter_upwards [eventually_gt_atTop 0, hin.eventually_const_lt
    (show radialMean μ r -1 < radialMean μ r by linarith)] with n hn happrox
  have hf := radialMean_derivative_lower hn (hp.1 n).2 (hk n) hr.le
  change _ - _ - C ≤ _ at hf
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [zeroMeasure_mass, macDerivative_natDegree, (hp.1 n).2, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_natCast, Nat.cast_sub (hk n), sub_div, div_self hn', le_div_iff₀ (log_pos hr)]
  nlinarith

/-- A sufficiently large input mean forces a surviving derivative coefficient,
and hence a point of large output on the same circle. The factor used to
normalize the logarithms is the input Mahler measure. -/
theorem derivative_large_value {N k : ℕ} (hN : 0 < N) {P : ℂ[X]} (hp : P.natDegree = N)
    (hk : k ≤ N) {r H : ℝ} (hr : 1 ≤ r) (hH : 0 ≤ H)
    (h : log 4 + H + (k:ℝ)/N * log r < radialMean (zeroMeasure N P) r) :
    ∃ z : ℂ, ‖z‖ = r ∧ exp (N*H) * radialMahler P 1 < ‖(macDerivative k P).eval z‖ := by
  let Q := macDerivative k P
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp₀ : P ≠ 0 := fun e => hN.ne' (by simpa [e] using hp.symm)
  have hq₀ : Q ≠ 0 := macDerivative_ne_zero_of_le hp₀ hp hk
  have hr₀ := zero_lt_one.trans_le hr
  have hM := radialMahler_pos hp₀ zero_lt_one
  have hg := log_le_log (radialMahler_pos hp₀ hr₀) (radialMahler_derivative_split P k hr)
  rw [log_mul (by positivity) (lt_max_of_lt_left hM).ne', log_mul (by positivity) (pow_ne_zero _ hr₀.ne'),
    log_pow, log_pow, hp] at hg
  rw [radialMean_zeroMeasure _ hp₀ hr, lt_div_iff₀ hn, add_mul,
    mul_right_comm _ (log r), div_mul_cancel₀ _ hn.ne'] at h
  change _ ≤ _ + log (max (radialMahler P 1) (radialMahler Q r)) at hg
  by_contra! bad
  have hb := radialMahler_le_of_sphere Q hr₀ (mul_pos (exp_pos _) hM) bad
  have hb' := log_le_log (radialMahler_pos hq₀ hr₀) hb
  rw [log_mul (exp_pos _).ne' hM.ne', log_exp] at hb'
  rcases le_total (radialMahler P 1) (radialMahler Q r) with he | he
  · rw [max_eq_right he] at hg
    linarith
  · rw [max_eq_left he] at hg
    nlinarith [mul_nonneg hn.le hH]

/-- The normalized derivative logarithms cannot collapse on all compact sets
when the derivative fraction tends to a value strictly below one. -/
theorem Prepares.derivative_noncollapse {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : t < 1)
    (hk₀ : Tendsto (fun n => (k n : ℝ)/n) atTop (𝓝 t)) (H : ℝ) (hH : 0 ≤ H) :
    ∃ r : ℝ, 1 < r ∧ ∀ᶠ n : ℕ in atTop, ∃ z : ℂ, ‖z‖ = r ∧
      exp (n*H) * radialMahler (P n) 1 < ‖(macDerivative (k n) (P n)).eval z‖ := by
  have hsl := circle_mean_mass μ
  rw [hp.mass_eq_one, NNReal.coe_one] at hsl
  let δ := (1-t)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlarge := hsl.eventually_const_lt (show t+δ < 1 by dsimp [δ]; linarith)
  have hlog := tendsto_log_atTop.eventually_ge_atTop ((log 4+H+1)/δ)
  obtain ⟨r, h, hr, hl⟩ := (hlarge.and ((eventually_gt_atTop (1:ℝ)).and hlog)).exists
  have hl₁ := (div_le_iff₀ hδ).mp hl
  change t + δ < radialMean μ r / log r at h
  rw [lt_div_iff₀ (log_pos hr)] at h
  have hin := weak_circle_means hp.2 0 (zero_lt_one.trans hr)
  change Tendsto (fun n => radialMean (zeroMeasure n (P n)) r) atTop (𝓝 (radialMean μ r)) at hin
  have hg := (hin.sub (hk₀.mul_const (log r))).eventually_const_lt
    (show log 4+H < radialMean μ r-t*log r by nlinarith)
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hg] with n hn hmean
  apply derivative_large_value hn (hp.1 n).2 (hk n) hr.le hH
  linarith

end ZeroEvolution
