/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessMeans

noncomputable section
open Polynomial MeasureTheory Filter Set Metric Real
open scoped Topology NNReal
namespace ZeroEvolution

theorem heat_logMahler_bound {N : ℕ} (hn : 0 < N) {P : ℂ[X]} (hp : P ≠ 0)
    (hQ : heat N τ P ≠ 0) {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (ht : ‖τ‖ ≤ b^2) :
    log (radialMahler (heat N τ P) r) ≤
    log 2 + (P.natDegree : ℝ)*log 2 + log (radialMahler P (r+b)) := by
  have he := log_le_log (radialMahler_pos hQ hr) (radialMahler_heat_le hn hp τ hr hb ht)
  have hpow : 0 < (2:ℝ)^P.natDegree := by positivity
  rw [log_mul (by norm_num) (mul_pos hpow (radialMahler_pos hp (add_pos hr hb))).ne',
    log_mul (by positivity) (radialMahler_pos hp (add_pos hr hb)).ne', log_pow] at he
  simpa only [add_assoc] using he

/-- Uniform comparison of the input and output root means, with an error independent
of the degree and the radii of individual roots. -/
theorem radialMean_heat_lower {N : ℕ} (hN : 0 < N) {P : ℂ[X]} (hp : P.natDegree = N)
    (τ : ℂ) {r b : ℝ} (hr : 1 ≤ r) (hb : 0 < b) (ht : ‖τ‖ ≤ b^2) :
    radialMean (zeroMeasure N P) r - (4*log 2 + log (1+b)) ≤
      radialMean (zeroMeasure N (heat N τ P)) (r+b) := by
  let Q := heat N τ P
  have hdeg : Q.natDegree = N := heat_natDegree hp τ
  have hp₀ : P ≠ 0 := fun e => hN.ne' (by simpa [e] using hp.symm)
  have hq₀ : Q ≠ 0 := fun e => hN.ne' (by simpa [e] using hdeg.symm)
  have hi := heat_inverse τ hp.le
  have h₁ := heat_logMahler_bound hN hp₀ (τ := τ) hq₀ zero_lt_one hb ht
  change log (radialMahler Q 1) ≤ _ at h₁
  have h₂ := heat_logMahler_bound hN hq₀ (τ := -τ) (by simpa [Q, hi] using hp₀)
    (zero_lt_one.trans_le hr) hb (by simpa using ht)
  change log (radialMahler (heat N (-τ) (heat N τ P)) r) ≤ _ at h₂
  rw [hi] at h₂
  rw [hdeg] at h₂
  rw [hp] at h₁
  have h₃ := radialMean_le_mass (zeroMeasure N P) (show 1 ≤ 1+b by linarith)
  rw [zeroMeasure_mass, hp, div_self (by exact_mod_cast hN.ne' : (N : ℝ≥0) ≠ 0)] at h₃
  simp only [NNReal.coe_one, one_mul] at h₃
  rw [radialMean_zeroMeasure _ hp₀ (by linarith)] at h₃
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [div_le_iff₀ hn] at h₃
  change radialMean (zeroMeasure N P) r - _ ≤ radialMean (zeroMeasure N Q) (r+b)
  rw [radialMean_zeroMeasure _ hp₀ hr, radialMean_zeroMeasure _ hq₀ (by linarith),
    le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
  have hn₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith [mul_le_mul_of_nonneg_right hn₁ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

/-- Every preparation has uniformly tight heat output for every fixed complex time.
The input roots may escape arbitrarily far along the preparation. -/
theorem Prepares.heat_tight {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (τ : ℂ) : IsTightMeasureSet (range (fun n => (zeroMeasure n (heat n τ (P n)) : Measure ℂ))) := by
  let b := max 1 (sqrt ‖τ‖)
  have hb : 0 < b := lt_max_of_lt_left zero_lt_one
  have ht : ‖τ‖ ≤ b^2 := by
    calc ‖τ‖ = (sqrt ‖τ‖)^2 := (sq_sqrt (norm_nonneg _)).symm
      _ ≤ _ := by gcongr; exact le_max_right ..
  let C := 4*log 2 + log (1+b)
  apply tight_of_radialMean
  intro ε hε
  let η := min ε (1/2)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη' : η ≤ ε := min_le_left ..
  have hη₁ : η ≤ 1 := (min_le_right ..).trans (by norm_num)
  have hsl := circle_mean_mass μ
  rw [hp.mass_eq_one, NNReal.coe_one] at hsl
  have hlarge := (hsl.eventually_const_lt (show 1-η/2 < 1 by linarith))
  have hlog := (tendsto_log_atTop.eventually_ge_atTop ((C+1+log 2)/(η/2)))
  obtain ⟨r, h, hr, hrb, hl⟩ := (hlarge.and ((eventually_gt_atTop (1 : ℝ)).and
    ((eventually_ge_atTop b).and hlog))).exists
  have hl₁ : C+1+log 2 ≤ log r*(η/2) := (div_le_iff₀ (by linarith)).mp hl
  have hplus : log (r+b) ≤ log 2 + log r := by
    rw [← log_mul (by norm_num) (zero_lt_one.trans hr).ne']
    exact log_le_log (by linarith) (by linarith)
  change 1-η/2 < radialMean μ r / log r at h
  rw [lt_div_iff₀ (log_pos hr)] at h
  refine ⟨r+b, by linarith, ?_⟩
  have hin := weak_circle_means hp.2 0 (zero_lt_one.trans hr)
  change Tendsto (fun n => radialMean (zeroMeasure n (P n)) r) atTop (𝓝 (radialMean μ r)) at hin
  filter_upwards [eventually_gt_atTop 0, hin.eventually_const_lt
    (show radialMean μ r -1 < radialMean μ r by linarith)] with n hn happrox
  have hf := radialMean_heat_lower hn (hp.1 n).2 τ hr.le hb ht
  change radialMean (zeroMeasure n (P n)) r - C ≤ _ at hf
  rw [zeroMeasure_mass, heat_natDegree (hp.1 n).2, div_self (by exact_mod_cast hn.ne' : (n : ℝ≥0) ≠ 0),
    NNReal.coe_one, le_div_iff₀ (log_pos (by linarith))]
  have hlog₀ := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  calc
    (1-ε)*log (r+b) ≤ (1-η)*log (r+b) := mul_le_mul_of_nonneg_right (sub_le_sub_left hη' _) (log_nonneg (by linarith))
    _ ≤ (1-η)*(log 2+log r) := mul_le_mul_of_nonneg_left hplus (sub_nonneg.mpr hη₁)
    _ ≤ _ := by nlinarith [mul_nonneg hη.le hlog₀]

/-- Inverse heat on a single fixed disk rules out local collapse after
normalization by the input Mahler measure. -/
theorem heat_noncollapse {N : ℕ} (hN : 0 < N) {P : ℂ[X]} (hp : P ≠ 0)
    (hdeg : P.natDegree ≤ N) (τ : ℂ) {b : ℝ} (hb : 0 < b) (ht : ‖τ‖ ≤ b^2) :
    ∃ z : ℂ, ‖z‖ ≤ 1+b ∧ radialMahler P 1 / 4 < ‖(heat N τ P).eval z‖ := by
  have hm := radialMahler_pos hp zero_lt_one
  obtain ⟨w, hw, hbig⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ radialMahler P 1 / 2 < ‖P.eval w‖ := by
    by_contra! h
    have := radialMahler_le_of_sphere P zero_lt_one (half_pos hm) h
    linarith
  by_contra! h
  have hd := heat_disk_bound hN (-τ) w (heat N τ P) hb (by simpa using ht)
    (show 0 ≤ radialMahler P 1 / 4 by positivity) (fun z hz => h z (by
      rw [mem_sphere, dist_eq_norm] at hz
      have hh := norm_add_le (z-w) w
      rwa [sub_add_cancel, hz, hw, add_comm] at hh))
  rw [heat_inverse τ hdeg] at hd
  linarith

end ZeroEvolution
