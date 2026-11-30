/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessCircleCoefficients
import ZeroEvolution.SemicircleExterior

noncomputable section
open Filter MeasureTheory Set Metric Polynomial Real
open scoped Topology ENNReal
namespace ZeroEvolution

/-- The inverse disk estimate transfers a polynomial maximum back to its input
with the only cost 2^(1/N). -/
theorem inverse_diskModulus {N : ℕ} (hn : 0 < N) {P : ℂ[X]} (hp : P ≠ 0)
    (hd : P.natDegree ≤ N) (τ w : ℂ) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) (ht : ‖τ‖ ≤ b^2) :
    compactModulus N P P (closedBall w r) ≤ ENNReal.ofReal ((2:ℝ)^((N:ℝ)⁻¹)) *
      compactModulus N P (heat N τ P) (closedBall w (r+b)) := by
  let Q := heat N τ P
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall w (r+b)).exists_isMaxOn
    ⟨w,mem_closedBall_self (add_nonneg hr hb.le)⟩ Q.continuous.norm.continuousOn
  apply iSup_le
  intro z
  have hz : ‖z.val-w‖ ≤ r := by simpa only [dist_eq_norm] using mem_closedBall.mp z.property
  have hraw := heat_disk_bound hn (-τ) (z:ℂ) Q hb (by simpa using ht) (norm_nonneg (Q.eval y))
    (fun x hx => isMaxOn_iff.mp hmax x (by
      have he : ‖x-z.val‖ = b := by simpa [mem_sphere,dist_eq_norm] using hx
      rw [mem_closedBall,dist_eq_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub x z.val w]))
  rw [show heat N (-τ) Q = P from heat_inverse τ hd] at hraw
  have hM := radialMahler_pos hp zero_lt_one
  have ha : ‖P.eval z.val‖/radialMahler P 1 ≤ 2*(‖Q.eval y‖/radialMahler P 1) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hraw hM.le
  have hpow := rpow_le_rpow (div_nonneg (norm_nonneg _) hM.le) ha (by positivity : 0 ≤ (N:ℝ)⁻¹)
  rw [Real.mul_rpow zero_le_two (div_nonneg (norm_nonneg _) hM.le)] at hpow
  apply (ENNReal.ofReal_le_ofReal hpow).trans
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
  apply mul_le_mul_right
  exact le_iSup (fun z : closedBall w (r+b) => ENNReal.ofReal (normalizedModulus N P Q z)) ⟨y,hy⟩

/-- All circle preparations have a recovery point in each enlarged disk,
with the same normalization as the canonical heat profile. -/
theorem Prepares.circle_heat_disk_recovery {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1)) (τ : ℂ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {η : FiniteMeasure ℂ} {c : ℝ}
    (hw : Tendsto (fun i => zeroMeasure (φ i) (heat (φ i) τ (P (φ i)))) atTop (𝓝 η))
    (hc : Tendsto (fun i => logOffset (φ i) (P (φ i)) (heat (φ i) τ (P (φ i)))) atTop (𝓝 c))
    {b r : ℝ} (hb : 0 < b) (ht : ‖τ‖ ≤ b^2) (hr : 1 ≤ r) :
    ∃ z : ℂ, ‖z‖ ≤ r+b ∧ ((log r : ℝ) : EReal) ≤ canonicalPotential η z + (c : EReal) := by
  let K := closedBall (0:ℂ) (r+b)
  have hr₀ := zero_lt_one.trans_le hr
  have hin := diskModulus_tendsto_weak (d := φ) (P := P ∘ φ) (Q := P ∘ φ)
    (fun i => (hp.1 _).1) (fun i => (hp.1 _).1) (fun i => (hp.1 _).2.le) (hp.2.comp hφ)
    (c := 0) (by simp [logOffset,tendsto_const_nhds]) 0 hr₀
  have hout := diskModulus_tendsto_weak (d := φ) (P := P ∘ φ) (Q := fun i => heat (φ i) τ (P (φ i)))
    (fun i => (hp.1 _).1) (fun i => heat_ne_zero _ (hp.1 _).1 _)
    (fun i => by simp [heat_natDegree_preserved,(hp.1 _).2]) hw hc (0:ℂ) (add_pos hr₀ hb)
  have h₂ : Tendsto (fun i => ENNReal.ofReal ((2:ℝ)^((φ i:ℝ)⁻¹))) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (2:ℝ))).rpow (tendsto_inv_atTop_nhds_zero_nat.comp hφ) (Or.inl two_ne_zero)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hh
  have hsup := le_of_tendsto_of_tendsto hin (ENNReal.Tendsto.mul h₂ (Or.inl one_ne_zero) hout (Or.inr ENNReal.one_ne_top))
    ((hφ.eventually_gt_atTop 0).mono fun i hi => inverse_diskModulus hi (hp.1 _).1 (hp.1 _).2.le τ 0 hr₀.le hb ht)
  rw [one_mul] at hsup
  obtain ⟨z,hz,hmax⟩ := ((canonicalPotential_upperSemicontinuous η).upperSemicontinuousOn K).exists_isMaxOn
    (s := K) ⟨0,mem_closedBall_self (add_pos hr₀ hb).le⟩ (isCompact_closedBall _ _)
  refine ⟨z,by simpa [K,mem_closedBall] using hz,?_⟩
  apply EReal.exp_le_exp_iff.mp
  let x : closedBall (0:ℂ) r := ⟨(r:ℂ),by simp [mem_closedBall,abs_of_pos hr₀]⟩
  have hval : EReal.exp (canonicalPotential (angular 1) x + ((0:ℝ):EReal)) = EReal.exp (log r : ℝ) := by
    simp [x,canonicalPotential_angular_one,abs_of_pos hr₀,max_eq_right hr]
  rw [← hval]
  apply (le_iSup_of_le x le_rfl).trans (hsup.trans ?_)
  apply iSup_le
  intro a
  exact EReal.exp_le_exp_iff.mpr (add_le_add (isMaxOn_iff.mp hmax a a.property) le_rfl)

/-- There are recovery points tending to infinity where the heat profile
approaches the full semicircle branch from above up to arbitrarily small error. -/
theorem Prepares.circle_heat_far_recovery {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1))
    {h : ℝ} (hh : 0 < h) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {η : FiniteMeasure ℂ} {c : ℝ}
    (hw : Tendsto (fun i => zeroMeasure (φ i) (heat (φ i) (-h) (P (φ i)))) atTop (𝓝 η))
    (hc : Tendsto (fun i => logOffset (φ i) (P (φ i)) (heat (φ i) (-h) (P (φ i)))) atTop (𝓝 c)) :
    ∃ z : ℕ → ℂ, Tendsto (fun i => ‖z i‖) atTop atTop ∧ ∀ ε > 0, ∀ᶠ i in atTop,
      ((semicirclePotential h hh (z i)-ε : ℝ):EReal) ≤ canonicalPotential η (z i) + (c : EReal) := by
  let r := fun i : ℕ => (i:ℝ)+1
  let b := sqrt h
  have hb : 0 < b := sqrt_pos.mpr hh
  have hr i : 1 ≤ r i := by dsimp [r]; linarith [i.cast_nonneg (α := ℝ)]
  have htop : Tendsto r atTop atTop := tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun n => by dsimp [r]; linarith) tendsto_natCast_atTop_atTop
  choose z hnorm hvalue using fun i => hp.circle_heat_disk_recovery (-h) hφ hw hc hb
    (by simp [b,abs_of_pos hh,hh.le]) (hr i)
  have hz : Tendsto (fun i => ‖z i‖) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro R
    let D := closedBall (0:ℂ) (max 0 R)
    obtain ⟨v,hv,hvmax⟩ := ((canonicalPotential_upperSemicontinuous η).upperSemicontinuousOn D).exists_isMaxOn
      (s := D) ⟨0,mem_closedBall_self (le_max_left ..)⟩ (isCompact_closedBall _ _)
    obtain ⟨A,hA,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr (canonicalPotential_ne_top η v))
    filter_upwards [(tendsto_log_atTop.comp htop).eventually_gt_atTop (A+c)] with i hi
    by_contra! hsmall
    have hD : z i ∈ D := by simpa [D,mem_closedBall] using hsmall.le.trans (le_max_right 0 R)
    have hh' := (hvalue i).trans (add_le_add ((isMaxOn_iff.mp hvmax _ hD).trans hA.le) (le_refl (c:EReal)))
    rw [← EReal.coe_add,EReal.coe_le_coe_iff] at hh'
    exact hi.not_ge hh'
  refine ⟨z,hz,?_⟩
  intro ε hε
  have hratio : Tendsto (fun i => log (1+b/r i)) atTop (𝓝 0) := by
    have h₁ := (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := b)).div_atTop htop)
    simp only [add_zero] at h₁
    simpa [Function.comp_def] using (continuousAt_log one_ne_zero).tendsto.comp h₁
  filter_upwards [(semicirclePotential_far_field hh hz).eventually_lt_const (half_pos hε),
    hratio.eventually_lt_const (half_pos hε),hz.eventually_gt_atTop 0] with i hi hrat hpos
  apply le_trans _ (hvalue i)
  apply EReal.coe_le_coe_iff.mpr
  have hr₀ := zero_lt_one.trans_le (hr i)
  have hlog := log_le_log hpos (hnorm i)
  rw [show r i+b = r i*(1+b/r i) by field_simp] at hlog
  rw [log_mul hr₀.ne' (by positivity)] at hlog
  linarith

end ZeroEvolution
