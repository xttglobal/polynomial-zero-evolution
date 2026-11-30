/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleHeatSums
import ZeroEvolution.CircleHeatFinite
import Mathlib.Data.Fin.VecNotation

noncomputable section
open Set Filter Polynomial Complex Finset MeasureTheory
open scoped Topology
namespace ZeroEvolution

def baselineHeatHeight (h : ℝ) (w : ℂ) := max 0 (heatMode h 1 w)

def twoGridHeatHeight (h s : ℝ) (w : ℂ) := max (baselineHeatHeight h w) (max (heatMode h s w) (heatMode h (1-s) w))

private theorem fraction_zero : Tendsto (fun n : ℕ => (0:ℝ)/n) atTop (𝓝 0) := by simp

theorem baseline_heat_profile {h : ℝ} (hh : 0 < h) :
    ∀ᵐ z : ℂ, Tendsto (fun n => normalizedModulus n (baselineGrid 1 n) (heat n (-h) (baselineGrid 1 n)) z)
      atTop (𝓝 (Real.exp (baselineHeatHeight h z))) := by
  let s : Fin 2 → ℝ := ![0,1]
  let j (i : Fin 2) (n : ℕ) := ![0,n] i
  let a (i : Fin 2) (_ : ℕ) : ℂ := ![-1,1] i
  have hS := finite_heat_modes_profile hh s (by intro i; fin_cases i <;> norm_num [s])
    (by intro i k he; fin_cases i <;> fin_cases k <;> norm_num [s] at *)
    j (by intro i; fin_cases i <;> exact .of_forall fun _ => by simp [j])
    (by intro i; fin_cases i <;> simp [s,j] <;> exact fraction_one)
    a (by intro i _; fin_cases i <;> simp [a])
  filter_upwards [hS] with z hz
  have he : univ.sup' univ_nonempty (fun i => heatMode h (s i) z) = baselineHeatHeight h z := by
    simp [show (univ : Finset (Fin 2)) = {0,1} by decide, sup'_insert, s, baselineHeatHeight, heatMode, hh]
  rw [he] at hz
  apply hz.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [Fin.sum_univ_two, a, j, normalizedModulus, exponentialSize, baseline_mahler, baseline_heat_eval hn.ne',
    sub_eq_neg_add]

set_option maxHeartbeats 1200000 in
theorem twoGrids_heat_profile {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hs' : s < 1/2)
    {j : ℕ → ℕ} (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 s)) :
    ∀ᵐ z : ℂ, Tendsto (fun n => normalizedModulus n (twoGrids 1 n (j n)) (heat n (-h) (twoGrids 1 n (j n))) z)
      atTop (𝓝 (Real.exp (twoGridHeatHeight h s z))) := by
  let S (i : Fin 4) : ℝ := match i.val with
    | 0 => 0 | 1 => s | 2 => 1-s | _ => 1
  let J (i : Fin 4) (n : ℕ) := match i.val with
    | 0 => 0 | 1 => j n | 2 => n-j n | _ => n
  let a (i : Fin 4) (n : ℕ) : ℂ := match i.val with
    | 0 => gridPhase n^(n-j n)
    | 1 => -(gridPhase n^(n-j n))
    | 2 => -1
    | _ => 1
  have hs1 : s < 1 := by linarith
  have hjn := eventual_lt_of_fraction hs1 hj fraction_one
  have hS := finite_heat_modes_profile hh S (by intro i; fin_cases i <;> simp [S] <;> linarith)
    (show Function.Injective S from (Fin.strictMono_iff_lt_succ.mpr (fun i => by
      fin_cases i
      · exact hs
      · change s<1-s; linarith
      · change 1-s<1; linarith)).injective)
    J (by intro i; filter_upwards [hjn] with n hn; fin_cases i <;> simp [J] <;> omega)
    (by
      intro i
      fin_cases i
      · simpa [J,S] using fraction_zero
      · exact hj
      · exact sub_fraction_limit fraction_one hj hs1
      · exact fraction_one)
    a (by intro i n; fin_cases i <;> simp [a, norm_pow])
  filter_upwards [hS] with z hz
  have he : univ.sup' univ_nonempty (fun i => heatMode h (S i) z) = twoGridHeatHeight h s z := by
    let F (i : Fin 4) := heatMode h (S i) z
    have h₀ : F 0=0 := by simp [F,S,heatMode]
    change univ.sup' univ_nonempty F = max (max 0 (F 3)) (max (F 1) (F 2))
    rw [← h₀]
    apply le_antisymm
    · apply sup'_le
      intro i _
      fin_cases i
      · exact (le_max_left ..).trans (le_max_left ..)
      · exact (le_max_left ..).trans (le_max_right ..)
      · exact (le_max_right ..).trans (le_max_right ..)
      · exact (le_max_right ..).trans (le_max_left ..)
    · exact max_le (max_le (le_sup' F (mem_univ (0 : Fin 4))) (le_sup' F (mem_univ (3 : Fin 4))))
        (max_le (le_sup' F (mem_univ (1 : Fin 4))) (le_sup' F (mem_univ (2 : Fin 4))))
  rw [he] at hz
  apply hz.congr'
  filter_upwards [hjn,(degree_atTop_of_fraction hs hj).eventually_gt_atTop 0] with n hn hn'
  simp [Fin.sum_univ_four, a, J, normalizedModulus, exponentialSize, twoGrids_mahler,
    twoGrids_heat_eval hn' hn, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

theorem baseline_heat_weak {h : ℝ} (hh : 0 < h) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ), η.mass = 1 ∧
      Tendsto (fun n => zeroMeasure n (heat n (-h) (baselineGrid 1 n))) atTop (𝓝 η) ∧
      ∀ᵐ z, normalizedPotential η z + c = baselineHeatHeight h z :=
  (baseline_prepares zero_lt_one).heat_weak_of_modulus_limit _ _ (baseline_heat_profile hh)

theorem twoGrids_heat_weak {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hs' : s < 1/2)
    {j : ℕ → ℕ} (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 s)) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ), η.mass = 1 ∧
      Tendsto (fun n => zeroMeasure n (heat n (-h) (twoGrids 1 n (j n)))) atTop (𝓝 η) ∧
      ∀ᵐ z, normalizedPotential η z + c = twoGridHeatHeight h s z :=
  (twoGrids_prepares zero_lt_one hs (by linarith) hj).heat_weak_of_modulus_limit _ _ (twoGrids_heat_profile hh hs hs' hj)

end ZeroEvolution
