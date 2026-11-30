/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatModeDerivative
import ZeroEvolution.CircleRealEnvelope
import ZeroEvolution.SemicircleMeanValue

noncomputable section
open Filter Set Metric Real Complex MeasureTheory InnerProductSpace
open scoped Topology
namespace ZeroEvolution

theorem heatMode_fold (h s : ℝ) (w : ℂ) : heatMode h s (foldedTarget w) = heatMode h s w := by
  unfold heatMode
  split <;> simp [semicirclePotential_fold]

theorem heatMode_continuous (h s : ℝ) : Continuous (heatMode h s) := by
  unfold heatMode
  split
  · exact continuous_const.mul (semicirclePotential_continuous _)
  · exact continuous_const

private theorem heatMode_harmonic (h s : ℝ) {w : ℂ} (hw : w.im ≠ 0) : HarmonicAt (heatMode h s) w := by
  unfold heatMode
  split
  · exact (semicirclePotential_harmonic_nonreal _ hw).const_smul
  · exact harmonicAt_const 0

private theorem folded_norm (z : ℂ) : ‖foldedTarget z‖ = ‖z‖ := by
  rw [Complex.norm_def,Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply, ← sq]

theorem heatMode_disk {h s : ℝ} (hh : 0 < h) (hs : s ∈ Icc (0:ℝ) 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : heatMode h s w ≤ max 0 (heatMode h 1 w) := by
  rw [← heatMode_fold h s w,← heatMode_fold h 1 w]
  let z := foldedTarget w
  have hz : ‖z‖ ≤ 1 := by rwa [folded_norm]
  let v (n : ℕ) : ℂ := (z + (regularizationScale n : ℂ)*I)/(1+regularizationScale n:ℝ)
  have hv : Tendsto v atTop (𝓝 z) := by
    have H := Complex.continuous_ofReal.continuousAt.tendsto.comp regularizationScale_limit
    simpa [v,Pi.div_def,Function.comp_def] using ((H.mul_const I).const_add z).div (H.const_add 1) (by norm_num : (1:ℂ)+0 ≠ 0)
  apply le_of_tendsto_of_tendsto ((heatMode_continuous h s).continuousAt.tendsto.comp hv)
    ((continuous_const.max (heatMode_continuous h 1)).continuousAt.tendsto.comp hv)
  apply Eventually.of_forall
  intro n
  let e : ℝ := regularizationScale n
  have hp : 0 < e := by exact_mod_cast regularizationScale_pos n
  have h₁ : (0:ℝ) < 1+e := by linarith
  change heatMode h s ((z+(e:ℂ)*I)/((1+e:ℝ):ℂ)) ≤ _
  apply heatMode_disk_first_quadrant hh hs
  · rw [Complex.div_ofReal_re]
    simpa [z,foldedTarget] using div_nonneg (abs_nonneg w.re) h₁.le
  · rw [Complex.div_ofReal_im]
    simpa [z,foldedTarget] using div_pos (add_pos_of_nonneg_of_pos (abs_nonneg w.im) hp) h₁
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₁,div_le_one h₁]
    exact (norm_add_le ..).trans (by simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] using add_le_add_right hz e)

private theorem heatMode_full_far {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ A : ℝ, ∀ z : ℂ, A ≤ ‖z‖ → heatMode h s z ≤ heatMode h 1 z := by
  by_contra! H
  choose z hz hb using fun n : ℕ => H (n:ℝ)
  have hn := tendsto_atTop_mono hz tendsto_natCast_atTop_atTop
  obtain ⟨n,h₁,h₂⟩ := (((heatMode_log_slope hh hs hn).eventually_lt (heatMode_log_slope hh zero_le_one hn) hs').and
    ((Real.tendsto_log_atTop.comp hn).eventually_gt_atTop 0)).exists
  exact (hb n).not_ge ((div_lt_div_iff_of_pos_right h₂).mp h₁).le

/-- The global mode comparison in the sharp positive uniqueness range. -/
theorem heatMode_global_envelope {h y s : ℝ} (hy : 1 < y) (he : returnEquation y = 0)
    (hh : y ≤ h) (hs : s ∈ Icc (0:ℝ) 1) (w : ℂ) :
    heatMode h s w ≤ max 0 (heatMode h 1 w) := by
  have h₀ : 0 < h := by linarith
  by_cases hdisk : ‖w‖ ≤ 1
  · exact heatMode_disk h₀ hs hdisk
  rcases eq_or_lt_of_le hs.2 with eq|hs'
  · rw [eq]; exact le_max_right .. 
  have hreal (z : ℂ) (hz : z.im = 0) (hr : 1 ≤ ‖z‖) : heatMode h s z ≤ heatMode h 1 z := by
    have eq : foldedTarget z = ((|z.re|:ℝ):ℂ) := by simp [foldedTarget,hz]
    have hn : 1 ≤ |z.re| := by simpa [← folded_norm z,eq,Complex.norm_real,Real.norm_eq_abs] using hr
    rw [← heatMode_fold h s z,← heatMode_fold h 1 z,eq]
    rcases eq_or_lt_of_le hs.1 with e|e
    · subst s
      simpa [heatMode,h₀,semicirclePotential_real h₀ (abs_nonneg _)] using realModeHeight_nonneg_supercritical hy he hh hn
    · simpa [heatMode,h₀,mul_pos h₀ e,semicirclePotential_real _ (abs_nonneg _)] using
        realModeHeight_full_ge hy he hh hn e hs.2
  by_cases hi : w.im = 0
  · exact (hreal w hi (le_of_not_ge hdisk)).trans (le_max_right ..)
  obtain ⟨A,ha⟩ := heatMode_full_far h₀ hs.1 hs'
  let R := max A ‖w‖+1
  let D := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < R ∧ z.im ≠ 0}
  let H (z : ℂ) := heatMode h 1 z-heatMode h s z
  have hw : w ∈ D := ⟨lt_of_not_ge hdisk, by dsimp [R]; linarith [le_max_right A ‖w‖],hi⟩
  have hopen : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_ne.preimage Complex.continuous_im))
  have hbdd : Bornology.IsBounded D := (isBounded_ball (x := (0:ℂ)) (r := R)).subset (fun z hz => by simpa using hz.2.1)
  let K := {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hcK : IsClosed K := (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hK : closure D ⊆ K := closure_minimal (fun z hz => ⟨hz.1.le,hz.2.1.le⟩) hcK
  have href : HasCircleMeanOn H D := harmonic_circle_mean fun z hz => (heatMode_harmonic h 1 hz.2.2).sub (heatMode_harmonic h s hz.2.2)
  have hbound (z : ℂ) (hz : z ∈ frontier D) : heatMode h s z ≤ heatMode h 1 z := by
    have hzK := hK (frontier_subset_closure hz)
    by_cases H₁ : ‖z‖ = 1
    · have hu := semicirclePotential_unit h₀ H₁
      have ht := (realModeHeight_tip_nonneg_iff h₀ hy he).mpr hh
      have hfull : 0 ≤ heatMode h 1 z := by
        simp only [heatMode,mul_one,dif_pos h₀,one_mul]
        have hval : semicirclePotential h h₀ 1=realModeHeight h 1 := by
          simpa only [Complex.ofReal_one] using semicirclePotential_real h₀ (show (0:ℝ) ≤ 1 by norm_num)
        exact (ht.trans_eq hval.symm).trans hu
      simpa only [max_eq_right hfull] using heatMode_disk h₀ hs H₁.le
    by_cases H₂ : ‖z‖ = R
    · exact ha z (by rw [H₂]; dsimp [R]; linarith [le_max_left A ‖w‖])
    apply hreal z _ hzK.1
    by_contra H₃
    exact hz.2 (hopen.interior_eq.symm ▸ (show z ∈ D from ⟨lt_of_le_of_ne hzK.1 (Ne.symm H₁),lt_of_le_of_ne hzK.2 H₂,H₃⟩))
  have hzero (z : ℂ) : canonicalPotential (0:FiniteMeasure ℂ) z = 0 := by simp [canonicalPotential,regularizedPotential]
  have HH := canonicalPotential_harmonic_boundary ((heatMode_continuous h 1).sub (heatMode_continuous h s))
    hopen hbdd href (μ := 0) (fun z hz => by rw [hzero]; exact_mod_cast sub_nonneg.mpr (hbound z hz)) w (subset_closure hw)
  rw [hzero] at HH
  exact (sub_nonneg.mp (by exact_mod_cast HH : 0 ≤ H w)).trans (le_max_right ..)

end ZeroEvolution
