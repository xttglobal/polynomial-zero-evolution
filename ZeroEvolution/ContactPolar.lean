/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactRecovery
import ZeroEvolution.ContactRepresentative

noncomputable section
open Filter Finset MeasureTheory Metric Set Real
open scoped Topology ENNReal
namespace ZeroEvolution

/-- Geometric radii for the layer decomposition of logarithmic energy. -/
def dyadicRadius (j : ℕ) : ℝ := (1/2 : ℝ)^j

theorem dyadicRadius_pos (j : ℕ) : 0 < dyadicRadius j := by unfold dyadicRadius; positivity

theorem dyadicRadius_antitone : Antitone dyadicRadius :=
  fun _ _ hj => pow_le_pow_of_le_one (by norm_num) (by norm_num) hj

theorem dyadicRadius_tendsto : Tendsto dyadicRadius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (.of_forall dyadicRadius_pos)

def diskMass (μ : FiniteMeasure ℂ) (z : ℂ) (j : ℕ) := (μ : Measure ℂ).real (closedBall z (dyadicRadius j))

/-- Truncated logarithmic energy of a point, discretized at dyadic scales. -/
def dyadicEnergy (μ : FiniteMeasure ℂ) (z : ℂ) (n : ℕ) :=
  ∑ j ∈ range n, diskMass μ z j

private def J (μ : FiniteMeasure ℂ) (w : ℂ) (n : ℕ) :=
  ∫ a, meanKernel w (dyadicRadius n) a ∂μ

private theorem one_layer {w a : ℂ} {r : ℝ} (hr : 0 < r) :
    (closedBall w (r/2)).indicator (fun _ => log 2) a ≤
      meanKernel w r a - meanKernel w (r/2) a ∧
    meanKernel w r a - meanKernel w (r/2) a ≤ (closedBall w r).indicator (fun _ => log 2) a := by
  have h := half_pos hr
  have hlog : log r - log (r/2) = log 2 := by rw [log_div hr.ne' (by norm_num)]; ring
  have hc (R : ℝ) : a ∈ closedBall w R ↔ ‖w-a‖ ≤ R := by rw [mem_closedBall, dist_eq_norm']
  have hB := (lt_max_of_lt_left zero_lt_one : 0 < max 1 ‖a‖)
  rw [meanKernel, meanKernel, log_div (lt_max_of_lt_left hr).ne' hB.ne',
    log_div (lt_max_of_lt_left h).ne' hB.ne']
  by_cases hR : ‖w-a‖ ≤ r
  · rw [indicator_of_mem ((hc _).mpr hR), max_eq_left hR]
    by_cases hd : ‖w-a‖ ≤ r/2
    · rw [indicator_of_mem ((hc _).mpr hd), max_eq_left hd]; constructor <;> linarith
    · rw [indicator_of_notMem (mt (hc _).mp hd), max_eq_right (le_of_not_ge hd)]
      have h0 := h.trans (lt_of_not_ge hd)
      constructor <;> linarith [log_le_log h0 hR, log_le_log h (lt_of_not_ge hd).le]
  · have hR' := lt_of_not_ge hR
    rw [indicator_of_notMem (mt (hc _).mp hR), indicator_of_notMem (mt (hc _).mp (by linarith : ¬ ‖w-a‖ ≤ r/2)),
      max_eq_right hR'.le, max_eq_right ((half_lt_self hr).trans hR').le]
    simp

private theorem mean_layer (μ : FiniteMeasure ℂ) (w : ℂ) (j : ℕ) :
    log 2 * diskMass μ w (j+1) ≤ J μ w j - J μ w (j+1) ∧
    J μ w j - J μ w (j+1) ≤ log 2 * diskMass μ w j := by
  have he : dyadicRadius (j+1) = dyadicRadius j / 2 := by simp [dyadicRadius, pow_succ, div_eq_mul_inv]
  have hI (k : ℕ) := integrable_meanKernel μ w (dyadicRadius_pos k)
  have hdisc (k : ℕ) : Integrable ((closedBall w (dyadicRadius k)).indicator (fun _ => log 2)) (μ : Measure ℂ) :=
    (integrable_const _).indicator measurableSet_closedBall
  have h (a : ℂ) := one_layer (w := w) (a := a) (dyadicRadius_pos j)
  simp only [← he] at h
  have h₁ := integral_mono (hdisc (j+1)) ((hI j).sub (hI (j+1))) (fun a => (h a).1)
  have h₂ := integral_mono ((hI j).sub (hI (j+1))) (hdisc j) (fun a => (h a).2)
  simp only [Pi.sub_apply, integral_sub (hI j) (hI (j+1)), integral_indicator_const _ measurableSet_closedBall,
    smul_eq_mul] at h₁ h₂
  exact ⟨by simpa [J, diskMass, mul_comm] using h₁, by simpa [J, diskMass, mul_comm] using h₂⟩

/-- A single dyadic decrease of the regularized logarithm lies between
`log 2` times the masses of the inner and outer disks. -/
theorem regularizedPotential_dyadic_layer (μ : FiniteMeasure ℂ) (x : ℂ) (j : ℕ) :
    let D := regularizedPotential μ (dyadicRadius j) x - regularizedPotential μ (dyadicRadius (j+1)) x
    log 2 * diskMass μ x (j+1) ≤ D ∧ D ≤ log 2 * diskMass μ x j := by
  have h (k : ℕ) : regularizedPotential μ (dyadicRadius k) x = J μ x k := by
    unfold regularizedPotential J truncatedLogKernel meanKernel
    congr 1
    funext b
    rw [log_div (lt_max_of_lt_left (dyadicRadius_pos k)).ne' (lt_max_of_lt_left zero_lt_one).ne']
  dsimp only
  simpa only [h] using mean_layer μ x j

/-- The dyadic energy differs from the drop of the Jensen mean, divided by
log 2, by at most one total mass. This includes atoms and unbounded source supports. -/
theorem dyadicEnergy_jensen (μ : FiniteMeasure ℂ) (w : ℂ) (n : ℕ) :
    let drop := (∫ a, meanKernel w 1 a ∂μ) - ∫ a, meanKernel w (dyadicRadius n) a ∂μ
    log 2 * (dyadicEnergy μ w n - μ.mass) ≤ drop ∧ drop ≤ log 2 * dyadicEnergy μ w n := by
  have hs : log 2 * (∑ j ∈ range n, diskMass μ w (j+1)) ≤ J μ w 0 - J μ w n ∧
      J μ w 0 - J μ w n ≤ log 2 * dyadicEnergy μ w n := by
    induction n with
    | zero => simp [dyadicEnergy]
    | succ n ih =>
      simp only [dyadicEnergy, sum_range_succ, mul_add] at *
      constructor <;> linarith [(mean_layer μ w n).1, (mean_layer μ w n).2]
  have he := sum_range_succ' (fun j => diskMass μ w j) n
  rw [sum_range_succ] at he
  have hmass : diskMass μ w 0 ≤ μ.mass := by
    exact measureReal_mono (μ := (μ : Measure ℂ)) (subset_univ _)
  have hn : 0 ≤ diskMass μ w n := ENNReal.toReal_nonneg
  change log 2 * (dyadicEnergy μ w n - μ.mass) ≤ J μ w 0 - J μ w n ∧ J μ w 0 - J μ w n ≤ log 2 * dyadicEnergy μ w n
  refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ (log_nonneg (by norm_num))) hs.1, hs.2⟩
  unfold dyadicEnergy
  linarith

/-- Boundedness of the dyadic energy is equivalent to a finite canonical log potential. -/
theorem canonicalPotential_ne_bot_iff_energy_bounded (μ : FiniteMeasure ℂ) (w : ℂ) :
    canonicalPotential μ w ≠ ⊥ ↔ ∃ C : ℝ, ∀ n, dyadicEnergy μ w n ≤ C := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hj (j : ℕ) : regularizedPotential μ (dyadicRadius j) w = J μ w j := by
    unfold regularizedPotential J truncatedLogKernel meanKernel
    congr 1
    funext a
    rw [log_div (lt_max_of_lt_left (dyadicRadius_pos j)).ne' (lt_max_of_lt_left zero_lt_one).ne']
  constructor
  · intro h
    have hm := EReal.coe_toReal (canonicalPotential_ne_top μ w) h
    refine ⟨(J μ w 0 - (canonicalPotential μ w).toReal)/log 2 + μ.mass, fun n => ?_⟩
    have hl := iInf_le (fun j => (regularizedPotential μ (dyadicRadius j) w : EReal)) n
    change canonicalPotential μ w ≤ _ at hl
    rw [← hm, hj, EReal.coe_le_coe_iff] at hl
    have hh := (dyadicEnergy_jensen μ w n).1
    change log 2 * (dyadicEnergy μ w n - μ.mass) ≤ J μ w 0 - J μ w n at hh
    rw [← sub_le_iff_le_add, le_div_iff₀ hlog]
    linarith
  · rintro ⟨C,hC⟩
    have hl : ((J μ w 0 - log 2*C : ℝ) : EReal) ≤ canonicalPotential μ w := by
      apply le_iInf
      intro n
      change _ ≤ (regularizedPotential μ (dyadicRadius n) w : EReal)
      rw [hj, EReal.coe_le_coe_iff]
      have hh := (dyadicEnergy_jensen μ w n).2
      change J μ w 0 - J μ w n ≤ log 2 * dyadicEnergy μ w n at hh
      linarith [mul_le_mul_of_nonneg_left (hC n) hlog.le]
    exact ne_of_gt ((EReal.bot_lt_coe _).trans_le hl)

end ZeroEvolution
