/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleRealEnvelope
import ZeroEvolution.HeatModeTies
import ZeroEvolution.SemicircleMeanValue
import ZeroEvolution.SemicircleOrder
import ZeroEvolution.PotentialAtInfinity

noncomputable section
open Set Metric Filter Complex MeasureTheory Real InnerProductSpace
open scoped Topology
namespace ZeroEvolution

/-- Equality with a harmonic majorant propagates along a connected subset
of the open region of comparison. -/
private theorem propagate_contact {μ : FiniteMeasure ℂ} {H : ℂ → ℝ} (hc : Continuous H)
    {D K : Set ℂ} (ho : IsOpen D) (hh : HasCircleMeanOn H D)
    (hle : ∀ z ∈ D, canonicalPotential μ z ≤ (H z:EReal))
    (hk : IsPreconnected K) (hsub : K ⊆ D) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K)
    (he : canonicalPotential μ a = (H a:EReal)) : canonicalPotential μ b = (H b:EReal) := by
  let C := connectedComponentIn D a
  have hC : C ⊆ D := connectedComponentIn_subset _ _
  have hK : K ⊆ C := hk.subset_connectedComponentIn ha hsub
  exact canonicalPotential_harmonic_contact hc ho.connectedComponentIn isPreconnected_connectedComponentIn
    (fun x r hr h => hh x r hr (h.trans hC)) (fun x hx => hle x (hC hx))
    (hK ha) he b (hK hb)

private theorem semicirclePotential_real_abs {h : ℝ} (hh : 0 < h) (x : ℝ) :
    semicirclePotential h hh (x:ℂ) = realModeHeight h |x| := by
  rw [← semicirclePotential_fold hh (x:ℂ)]
  simpa [foldedTarget] using semicirclePotential_real hh (abs_nonneg x)

private theorem shift_upper {u : EReal} {c b : ℝ} (h : u+(c:EReal) ≤ (b:EReal)) :
    u ≤ ((b-c:ℝ):EReal) := by
  simpa [sub_eq_add_neg,add_comm] using (potential_shift_le_iff u (-c) b).mp (by simpa using h)

private theorem shift_lower {u : EReal} {c b : ℝ} (h : (b:EReal) ≤ u+(c:EReal)) :
    ((b-c:ℝ):EReal) ≤ u := by
  cases u using EReal.rec with
  | bot => simp at h
  | top => simp
  | coe a => rw [← EReal.coe_add,EReal.coe_le_coe_iff] at h; exact_mod_cast (by linarith : b-c ≤ a)

theorem semicirclePotential_exterior_positive {h : ℝ} (hh : 0 < h) :
    ∃ R : ℝ, 2*Real.sqrt h < R ∧ ∀ z : ℂ, R < ‖z‖ → 0 < semicirclePotential h hh z := by
  by_contra! H
  choose z hz hneg using fun n : ℕ => H (max (2*Real.sqrt h) (n:ℝ)+1)
    (by linarith [le_max_left (2*Real.sqrt h) (n:ℝ)])
  have ht : Tendsto (fun n => ‖z n‖) atTop atTop := tendsto_atTop_mono
    (fun n => (le_max_right (2*Real.sqrt h) (n:ℝ)).trans (by linarith [hz n])) tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hlog⟩ := (((semicirclePotential_far_field hh ht).eventually_const_lt (by norm_num : (-1:ℝ)<0)).and
    ((Real.tendsto_log_atTop.comp ht).eventually_gt_atTop 1)).exists
  change 1 < Real.log ‖z n‖ at hlog
  linarith [hneg n]

/-- Far-field recovery and the sharp Gaussian bound determine the canonical
log profile almost everywhere, including inside the flat part of the potential. -/
theorem circle_canonical_recovery {h : ℝ} (hh' : 1 < h) {μ : FiniteMeasure ℂ} {c : ℝ}
    (hle : ∀ z : ℂ, canonicalPotential μ z+(c:EReal) ≤ (max 0 (semicirclePotential h (zero_lt_one.trans hh') z):ℝ))
    {q : ℕ → ℂ} (hq : Tendsto (fun n => ‖q n‖) atTop atTop)
    (hfar : ∀ ε > 0, ∀ᶠ n in atTop, ((semicirclePotential h (zero_lt_one.trans hh') (q n)-ε:ℝ):EReal) ≤
      canonicalPotential μ (q n)+(c:EReal))
    (hgauss : ∃ x : ℝ, (x^2/(2*h):ℝ) ≤ canonicalPotential μ (x:ℂ)+(c:EReal)) :
    ∀ᵐ z : ℂ, normalizedPotential μ z+c = max 0 (semicirclePotential h (zero_lt_one.trans hh') z) := by
  have hh := zero_lt_one.trans hh'
  let F := semicirclePotential h hh
  have hc : Continuous F := semicirclePotential_continuous hh
  obtain ⟨R,hR,hpos⟩ := semicirclePotential_exterior_positive hh
  have hR₀ : 0 < R := (mul_pos (by norm_num : (0:ℝ) < 2) (Real.sqrt_pos.2 hh)).trans hR
  have hext : ∀ z : ℂ, R < ‖z‖ → canonicalPotential μ z = ((F z-c:ℝ):EReal) := by
    apply exterior_equality_of_recovery (H := fun z => F z-c) (hc.sub continuous_const) hR₀
    · intro a r hr hd
      change circleAverage (F - fun _ => c) a r = _
      rw [circleAverage_sub hc.continuousOn.circleIntegrable' continuous_const.continuousOn.circleIntegrable',circleAverage_const]
      exact congrArg (·-c) (semicirclePotential_mean_outside hh a r hr (hd.trans fun v hv => hR.trans hv))
    · intro z hz
      apply shift_upper
      simpa [F,max_eq_right (hpos z hz).le] using hle z
    · exact hq
    · intro ε hε
      filter_upwards [hfar ε hε] with n hn
      simpa [F,sub_right_comm] using shift_lower hn
  have hpositive (z : ℂ) (hz : 0 < F z) (hi : z.im ≠ 0) :
      canonicalPotential μ z = ((F z-c:ℝ):EReal) := by
    let D := {w : ℂ | 0 < F w ∧ w.im ≠ 0}
    let p (t : ℝ) : ℂ := (z.re:ℂ)+(t*z.im:ℝ)*I
    have hp : Continuous p := by unfold p; fun_prop
    have p₁ : p 1 = z := by simp [p]
    have hsub : p '' Ici 1 ⊆ D := by
      rintro _ ⟨t,ht,rfl⟩
      have ht' : (1:ℝ) ≤ t := ht
      have ht₀ : 0 < t := zero_lt_one.trans_le ht'
      refine ⟨hz.trans_le ?_,by simpa [p] using mul_ne_zero ht₀.ne' hi⟩
      rw [← p₁]
      apply semicirclePotential_vertical_mono
      rw [one_mul,abs_mul,abs_of_pos ht₀]
      exact le_mul_of_one_le_left (abs_nonneg _) ht'
    let T := 1+R/|z.im|
    have hT : 1 ≤ T := by dsimp [T]; linarith [div_nonneg hR₀.le (abs_nonneg z.im)]
    have he : R < ‖p T‖ := by
      apply lt_of_lt_of_le _ (Complex.abs_im_le_norm _)
      change R < |((z.re:ℂ)+(T*z.im:ℝ)*I).im|
      rw [show ((z.re:ℂ)+(T*z.im:ℝ)*I).im = T*z.im by simp,abs_mul]
      rw [abs_of_nonneg (zero_le_one.trans hT)]
      dsimp [T]
      rw [add_mul,one_mul,div_mul_cancel₀ _ (abs_ne_zero.mpr hi)]
      linarith [abs_pos.mpr hi]
    apply propagate_contact (hc.sub continuous_const)
      ((isOpen_lt continuous_const hc).inter (isOpen_ne.preimage Complex.continuous_im))
      (harmonic_circle_mean (D := D) fun a ha => (semicirclePotential_harmonic_nonreal hh ha.2).sub (harmonicAt_const c))
      (fun a ha => shift_upper (by
        have hfa : 0 < semicirclePotential h hh a := ha.1
        simpa only [max_eq_right hfa.le] using hle a))
      (isPreconnected_Ici.image p hp.continuousOn) hsub ⟨T,hT,rfl⟩ ⟨1,show (1:ℝ) ≤ 1 from le_rfl,p₁⟩ (hext _ he)
  have hnegative (z : ℂ) (hz : F z < 0) : canonicalPotential μ z = ((-c:ℝ):EReal) := by
    let D := {w : ℂ | F w < 0}
    have hd : IsOpen D := isOpen_lt hc continuous_const
    have hmaj (w : ℂ) (hw : w ∈ D) : canonicalPotential μ w ≤ ((-c:ℝ):EReal) := by
      simpa using shift_upper (show canonicalPotential μ w + (c:EReal) ≤ ((0:ℝ):EReal) by
        simpa [max_eq_left (show F w ≤ 0 from hw.le),F] using hle w)
    have hline := semicirclePotential_re_le hh z
    have hreal : realModeHeight h |z.re| < 0 := by rw [← semicirclePotential_real_abs hh]; exact hline.trans_lt hz
    have h₀ : realModeHeight h 0 < 0 := (realModeHeight_plateau_segment hh' (abs_nonneg _) hreal
      (show (0:ℝ) ∈ Icc 0 |z.re| from ⟨le_rfl,abs_nonneg _⟩)).trans_lt hreal
    have hc₀ : (Real.log h-1)/2 < 0 := by simpa [realModeHeight,hh.le] using h₀
    obtain ⟨x,hx⟩ := hgauss
    have hupper := EReal.coe_le_coe_iff.mp (hx.trans (hle (x:ℂ)))
    rw [semicirclePotential_real_abs hh] at hupper
    have hpen := realModeHeight_gaussian hh (abs_nonneg x)
    rw [sq_abs] at hpen
    have he : x = 0 := by
      rcases le_max_iff.mp hupper with hb|hb
      · have := (div_le_iff₀ (by positivity : 0 < 2*h)).mp hb
        nlinarith [sq_nonneg x]
      · linarith
    subst x
    have hmem : (0:ℂ) ∈ D := by
      change semicirclePotential h hh 0 < 0
      have h := semicirclePotential_real_abs hh 0
      simpa only [Complex.ofReal_zero,abs_zero] using h.trans_lt (by simpa only [abs_zero] using h₀)
    have hzero : canonicalPotential μ 0 = ((-c:ℝ):EReal) := by
      apply le_antisymm (hmaj _ hmem)
      simpa using shift_lower hx
    have propagate {p : ℝ → ℂ} (hp : Continuous p) (hsub : p '' Icc 0 1 ⊆ D)
        (he : canonicalPotential μ (p 0) = ((-c:ℝ):EReal)) :
        canonicalPotential μ (p 1) = ((-c:ℝ):EReal) :=
      propagate_contact (H := fun _ => -c) continuous_const hd
        (harmonic_circle_mean fun _ _ => harmonicAt_const _) hmaj
        (isPreconnected_Icc.image p hp.continuousOn) hsub
        ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩ ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩ he
    have hsegment : canonicalPotential μ (z.re:ℂ) = ((-c:ℝ):EReal) := by
      let p (t : ℝ) : ℂ := (t*z.re:ℝ)
      have hp : Continuous p := by unfold p; fun_prop
      have hsub : p '' Icc 0 1 ⊆ D := by
        rintro _ ⟨t,ht,rfl⟩
        change semicirclePotential h hh ((t*z.re:ℝ):ℂ) < 0
        rw [semicirclePotential_real_abs hh,abs_mul,abs_of_nonneg ht.1]
        exact (realModeHeight_plateau_segment hh' (abs_nonneg _) hreal
          ⟨mul_nonneg ht.1 (abs_nonneg _),mul_le_of_le_one_left (abs_nonneg _) ht.2⟩).trans_lt hreal
      simpa [p] using propagate hp hsub (by simpa [p] using hzero)
    let p (t : ℝ) : ℂ := (z.re:ℂ)+(t*z.im:ℝ)*I
    have hp : Continuous p := by unfold p; fun_prop
    have hsub : p '' Icc 0 1 ⊆ D := by
      rintro _ ⟨t,ht,rfl⟩
      have hm := semicirclePotential_vertical_mono hh z.re (y := t*z.im) (v := z.im)
        (by rw [abs_mul,abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2)
      exact (by simpa [p,F] using hm : F (p t) ≤ F z).trans_lt hz
    simpa [p] using propagate hp hsub (by simpa [p] using hsegment)
  have hne := heatMode_ne_ae (s := 0) (t := 1) hh le_rfl zero_le_one zero_ne_one
  have hn : ∀ᵐ z : ℂ, z.im ≠ 0 := by
    have h : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).tendsto_ae.eventually (volume.ae_ne 0)
    exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.tendsto_ae.eventually h
  filter_upwards [canonicalPotential_ae μ,hne,hn] with z hz hne hz'
  have hF : 0 ≠ F z := by simpa [heatMode,F,hh] using hne
  rcases lt_or_gt_of_ne hF with h|h
  · have H := hpositive z h hz'
    rw [hz,EReal.coe_eq_coe_iff] at H
    change _ = max 0 (F z)
    rw [max_eq_right h.le]; linarith
  · have H := hnegative z h
    rw [hz,EReal.coe_eq_coe_iff] at H
    change _ = max 0 (F z)
    rw [max_eq_left h.le]; linarith

end ZeroEvolution

