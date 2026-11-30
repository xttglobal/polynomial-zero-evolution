/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic

noncomputable section
open Filter Real
open scoped Topology
namespace ZeroEvolution

/-- Growth of a positive fraction of the input degree. -/
theorem degree_atTop_of_fraction {j : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 s)) : Tendsto j atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (hj.pos_mul_atTop hs (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [hn.ne']

private theorem log_factorial_per_degree :
    Tendsto (fun n : ℕ => log (n.factorial : ℝ) / n - log n) atTop (𝓝 (-1)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).div_atTop hn
  have h₂ : Tendsto (fun n : ℕ => log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  have h₃ := tendsto_const_div_atTop_nhds_zero_nat (log 2)
  have h := (h₁.add ((h₃.add h₂).div_const 2)).sub (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [zero_add, zero_div, zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul two_ne_zero hn',
    Real.log_div hn' (exp_pos 1).ne', Real.log_exp]
  field_simp
  ring

/-- The logarithms of factorials are centered before taking the four-term difference.
This permits arbitrary integer schedules with the prescribed limiting fractions. -/
theorem scaled_factorial_limit {j : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 s)) :
    Tendsto (fun n => (log ((j n).factorial : ℝ) - j n * log n) / n)
      atTop (𝓝 (s * (-1 + log s))) := by
  have htop := degree_atTop_of_fraction hs hj
  apply (hj.mul ((log_factorial_per_degree.comp htop).add (hj.log hs.ne'))).congr'
  filter_upwards [eventually_gt_atTop 0, htop.eventually_gt_atTop 0] with n hn hjn
  dsimp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hj' : (j n : ℝ) ≠ 0 := by exact_mod_cast hjn.ne'
  rw [Real.log_div hj' hn']
  field_simp
  ring

def gridRadius (n j k : ℕ) : ℝ :=
  exp ((log (j.descFactorial k : ℝ) - log (n.descFactorial k : ℝ)) / (n-j : ℕ))

theorem gridRadius_pos (n j k : ℕ) : 0 < gridRadius n j k := exp_pos _

theorem gridRadius_pow (n j k : ℕ) (hkn : k ≤ j) (hjn : j < n) :
    gridRadius n j k ^ (n-j) = (j.descFactorial k : ℝ) / (n.descFactorial k : ℝ) := by
  have hd : ((n-j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hjn).ne'
  have h₁ : 0 < (j.descFactorial k : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hkn
  have h₂ : 0 < (n.descFactorial k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hkn.trans hjn.le)
  rw [gridRadius, ← exp_nat_mul, mul_comm (↑(n-j) : ℝ), div_mul_cancel₀ _ hd, ← log_div h₁.ne' h₂.ne',
    exp_log (div_pos h₁ h₂)]

private theorem log_descFactorial (j k : ℕ) (h : k ≤ j) :
    log (j.descFactorial k : ℝ) = log (j.factorial : ℝ) - log ((j-k).factorial : ℝ) := by
  have he : ((j-k).factorial : ℝ) * (j.descFactorial k : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  rw [← he, log_mul (by positivity) (by exact_mod_cast (Nat.descFactorial_pos.mpr h).ne')]
  ring

theorem sub_fraction_limit {j k : ℕ → ℕ} {s t : ℝ}
    (hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 s))
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 t))
    (hlt : t < s) :
    Tendsto (fun n => ((j n - k n : ℕ) : ℝ) / n) atTop (𝓝 (s-t)) := by
  apply (hj.sub hk).congr'
  filter_upwards [hk.eventually_lt hj hlt, eventually_gt_atTop 0] with n h hn
  have hkj : k n ≤ j n := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity)).mp h).le
  simp [Nat.cast_sub hkj, sub_div]

/-- Limit of the radius of the surviving nonzero grid in §6, with the integral
there evaluated by the primitive of log. -/
theorem gridRadius_limit {j k : ℕ → ℕ} {s t : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    (hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 s))
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n => gridRadius n (j n) (k n)) atTop
      (𝓝 (exp ((s * log s - (s-t)*log (s-t) + (1-t)*log (1-t)) / (1-s)))) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  have hF := (((scaled_factorial_limit (ht.trans hts) hj).sub
    (scaled_factorial_limit (sub_pos.mpr hts) (sub_fraction_limit hj hk hts))).sub
    (scaled_factorial_limit zero_lt_one h1)).add
    (scaled_factorial_limit (sub_pos.mpr (hts.trans hs)) (sub_fraction_limit h1 hk (hts.trans hs)))
  have hlim := Real.continuous_exp.continuousAt.tendsto.comp (hF.div (sub_fraction_limit h1 hj hs) (sub_pos.mpr hs).ne')
  simp only [log_one] at hlim
  convert hlim.congr' _ using 2
  · congr 2
    ring
  · filter_upwards [hk.eventually_lt hj hts, hj.eventually_lt h1 hs, eventually_gt_atTop 0]
      with n hkj hjn hn
    have hk' : k n ≤ j n := by exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity)).mp hkj).le
    have hj' : j n < n := by exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).mp hjn
    dsimp
    rw [gridRadius, log_descFactorial _ _ hk', log_descFactorial _ _ (hk'.trans hj'.le)]
    push_cast [Nat.cast_sub hk', Nat.cast_sub hj'.le, Nat.cast_sub (hk'.trans hj'.le)]
    congr 1
    field_simp
    ring

end ZeroEvolution
