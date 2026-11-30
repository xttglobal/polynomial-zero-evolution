/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactRepresentative
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Complex.Harmonic.MeanValue

noncomputable section
open Set Filter Complex Metric MeasureTheory Real InnerProductSpace
open scoped Topology
namespace ZeroEvolution

private theorem angle_mem_support {t : ℝ} (ht : t ∈ Icc 0 (2*π)) :
    t ∈ (volume.restrict (Ioc (0:ℝ) (2*π))).support := by
  have H : Ioo (0:ℝ) (2*π) ⊆ (volume.restrict (Ioc (0:ℝ) (2*π))).support := by
    intro x hx
    apply Measure.interior_inter_support
    exact ⟨interior_mono (show Ioo (0:ℝ) (2*π) ⊆ Ioc 0 (2*π) from Ioo_subset_Ioc_self)
      (show x ∈ interior (Ioo (0:ℝ) (2*π)) by simpa using hx), by simp [Measure.support_eq_univ]⟩
  exact (closure_minimal H Measure.isClosed_support) (by simpa [closure_Ioo two_pi_pos.ne'] using ht)

/-- Equality in the circular submean comparison propagates to every point
of that circle, even when the charge has logarithmic poles. -/
theorem canonicalPotential_eq_on_sphere {μ : FiniteMeasure ℂ} {H : ℂ → ℝ} (hc : Continuous H)
    {a : ℂ} {r : ℝ} (hr : 0 < r) (hbound : ∀ z ∈ sphere a r, canonicalPotential μ z ≤ (H z : EReal))
    (he : canonicalPotential μ a = (H a : EReal)) (hmean : circleAverage H a r = H a) :
    ∀ z ∈ sphere a r, canonicalPotential μ z = (H z : EReal) := by
  let T := volume.restrict (Ioc (0:ℝ) (2*π))
  let γ := circleMap a r
  let F (t : ℝ) := (canonicalPotential μ (γ t)).toReal
  let G (t : ℝ) := H (γ t)
  have hg : Continuous γ := by unfold γ; fun_prop
  have hγ (t : ℝ) : γ t ∈ sphere a r := by simpa [γ,abs_of_pos hr] using circleMap_mem_sphere' a r t
  obtain ⟨hU,hV⟩ := canonicalPotential_submean μ a hr
  have hG : CircleIntegrable H a r := hc.continuousOn.circleIntegrable'
  rw [CircleIntegrable,intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le] at hU hG
  have hfin := canonicalPotential_circle_ae μ a hr
  have hle : F ≤ᵐ[T] G := by
    filter_upwards [hfin] with t ht
    have H' := hbound (γ t) (hγ t)
    change canonicalPotential μ (γ t) = _ at ht
    rw [ht] at H'
    simpa [F,G,ht] using (EReal.coe_le_coe_iff.mp H')
  have hlo : (∫ t, G t ∂T) ≤ ∫ t, F t ∂T := by
    rw [he,← hmean] at hV
    have h := EReal.coe_le_coe_iff.mp hV
    simp only [circleAverage,smul_eq_mul,intervalIntegral.integral_of_le two_pi_pos.le] at h
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr two_pi_pos)).mp h
  have heq := (integral_eq_iff_of_ae_le hU hG hle).mp ((integral_mono_ae hU hG hle).antisymm hlo)
  have hrev : ∀ᵐ t ∂T, (H (γ t):EReal) ≤ canonicalPotential μ (γ t) := by
    filter_upwards [hfin,heq] with t ht ht'
    change canonicalPotential μ (γ t) = _ at ht
    change (canonicalPotential μ (γ t)).toReal = H (γ t) at ht'
    rw [ht,EReal.toReal_coe] at ht'
    rw [ht,ht']
  intro z hz
  obtain ⟨t,ht,rfl⟩ : z ∈ γ '' Ioc 0 (2*π) := by simpa [γ,abs_of_pos hr] using hz
  apply (hbound _ (hγ t)).antisymm
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  have hU' := ((canonicalPotential_upperSemicontinuous μ (γ t)) b hb)
  have hG' := ((continuous_coe_real_ereal.comp hc).continuousAt (x := γ t)).eventually_const_lt hb'
  have hloc := (hg.tendsto t).eventually (hU'.and hG')
  have hm : 0 < T {v | canonicalPotential μ (γ v) < b ∧ b < (H (γ v) : EReal)} :=
    (Measure.mem_support_iff_forall (μ := T) t).mp (angle_mem_support ⟨ht.1.le,ht.2⟩) _ hloc
  obtain ⟨v,hv,hv'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm.ne' (ae_restrict_of_ae hrev)
  exact (hv.1.trans hv.2).not_ge hv'

/-- Circle mean value property on disks contained in the comparison region. -/
def HasCircleMeanOn (H : ℂ → ℝ) (D : Set ℂ) : Prop :=
  ∀ a : ℂ, ∀ r : ℝ, 0 < r → closedBall a r ⊆ D → circleAverage H a r = H a

theorem harmonic_circle_mean {H : ℂ → ℝ} {D : Set ℂ} (h : HarmonicOnNhd H D) : HasCircleMeanOn H D :=
  fun _ _ hr hd => _root_.HarmonicOnNhd.circleAverage_eq (h.mono (by simpa [abs_of_pos hr] using hd))

/-- Strong comparison of a normalized logarithmic potential with a function
satisfying the mean value property on an open connected comparison region. -/
theorem canonicalPotential_harmonic_contact {μ : FiniteMeasure ℂ} {H : ℂ → ℝ} (hc : Continuous H)
    {D : Set ℂ} (ho : IsOpen D) (hd : IsPreconnected D) (hh : HasCircleMeanOn H D)
    (hle : ∀ z ∈ D, canonicalPotential μ z ≤ (H z : EReal)) {a : ℂ} (ha : a ∈ D)
    (he : canonicalPotential μ a = (H a : EReal)) : ∀ z ∈ D, canonicalPotential μ z = (H z : EReal) := by
  let A := {z ∈ D | canonicalPotential μ z = (H z : EReal)}
  let B := {z ∈ D | canonicalPotential μ z < (H z : EReal)}
  have hA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx.1)
    apply mem_of_superset (ball_mem_nhds x hr)
    intro z hz
    refine ⟨hsub hz,?_⟩
    by_cases e : z = x
    · simpa [e] using hx.2
    let t := dist z x
    have ht : 0 < t := dist_pos.mpr e
    have hcl : closedBall x t ⊆ D := (closedBall_subset_ball (show t < r from hz)).trans hsub
    apply canonicalPotential_eq_on_sphere hc ht (fun q hq => hle q (hcl (sphere_subset_closedBall hq))) hx.2
      (hh x t ht hcl) z
    rfl
  have hB : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨b,hb,hb'⟩ := exists_between hx.2
    filter_upwards [ho.mem_nhds hx.1,canonicalPotential_upperSemicontinuous μ x b hb,
      (continuous_coe_real_ereal.comp hc).continuousAt.eventually_const_lt hb'] with z hz h₁ h₂
    exact ⟨hz,h₁.trans h₂⟩
  have cover : D ⊆ A ∪ B := by intro z hz; rcases (hle z hz).eq_or_lt with h|h; exacts [Or.inl ⟨hz,h⟩,Or.inr ⟨hz,h⟩]
  intro z hz
  by_contra hn
  have hza : z ∈ B := ⟨hz,lt_of_le_of_ne (hle z hz) hn⟩
  obtain ⟨b,_,h₁,h₂⟩ := hd A B hA hB cover ⟨a,ha,ha,he⟩ ⟨z,hz,hza⟩
  exact h₂.2.ne h₁.2


theorem potential_shift_le_iff (u : EReal) (b c : ℝ) :
    u+((-b:ℝ):EReal) ≤ (c:EReal) ↔ u ≤ ((b+c:ℝ):EReal) := by
  cases u using EReal.rec with
  | bot => simp only [EReal.bot_add,bot_le,EReal.bot_ne_coe,iff_self]
  | top => simp only [EReal.top_add_coe,top_le_iff,EReal.coe_ne_top,EReal.top_ne_coe,iff_self]
  | coe a => rw [← EReal.coe_add, EReal.coe_le_coe_iff,EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith

private theorem shift_eq_iff (u : EReal) (b c : ℝ) :
    u+((-b:ℝ):EReal) = (c:EReal) ↔ u = ((b+c:ℝ):EReal) := by
  cases u using EReal.rec with
  | bot => simp only [EReal.bot_add,bot_le,EReal.bot_ne_coe,iff_self]
  | top => simp only [EReal.top_add_coe,top_le_iff,EReal.coe_ne_top,EReal.top_ne_coe,iff_self]
  | coe a => rw [← EReal.coe_add, EReal.coe_eq_coe_iff,EReal.coe_eq_coe_iff]; constructor <;> intro h <;> linarith

/-- Boundary comparison for canonical logarithmic potentials on a bounded
open set. The reference only has to be harmonic in the interior. -/
theorem canonicalPotential_harmonic_boundary {μ : FiniteMeasure ℂ} {H : ℂ → ℝ} (hc : Continuous H)
    {D : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D) (hh : HasCircleMeanOn H D)
    (hle : ∀ z ∈ frontier D, canonicalPotential μ z ≤ (H z : EReal)) :
    ∀ z ∈ closure D, canonicalPotential μ z ≤ (H z : EReal) := by
  let F (z : ℂ) := canonicalPotential μ z + ((-H z:ℝ):EReal)
  have hF : UpperSemicontinuous F := fun z =>
    UpperSemicontinuousAt.add' (canonicalPotential_upperSemicontinuous μ z)
      ((continuous_coe_real_ereal.comp hc.neg).continuousAt.upperSemicontinuousAt)
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
  intro z hz
  by_contra! hn
  have hpos : (0:EReal) < F z := lt_of_not_ge (fun e => hn.not_ge (by simpa using (potential_shift_le_iff _ _ 0).mp e))
  obtain ⟨a,ha,hmax⟩ := (hF.upperSemicontinuousOn (closure D)).exists_isMaxOn
    ⟨z,hz⟩ hb.isCompact_closure
  have hpot : 0 < F a := hpos.trans_le (hmax hz)
  have hT : F a ≠ ⊤ := EReal.add_ne_top (canonicalPotential_ne_top μ a) (EReal.coe_ne_top _)
  let m := (F a).toReal
  have hme : (m:EReal) = F a := EReal.coe_toReal hT (ne_bot_of_gt hpot)
  let A := closure D ∩ F ⁻¹' Ici (m:EReal)
  have closed : IsClosed A := isClosed_closure.inter (hF.isClosed_preimage _)
  have hm (b : ℂ) (h : b ∈ closure D) : F b ≤ (m:EReal) := hme.symm ▸ hmax h
  have hA (b : ℂ) (h : b ∈ A) : b ∈ D := by
    by_contra e
    have hf : b ∈ frontier D := by rw [frontier,ho.interior_eq]; exact ⟨h.1,e⟩
    have hb₀ := (potential_shift_le_iff (canonicalPotential μ b) (H b) 0).mpr (by simpa using hle b hf)
    exact (hpot.trans_le (hme ▸ h.2)).not_ge hb₀
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro b h
    obtain ⟨r,hr,hD⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hA b h))
    let G := fun w => H w+m
    have hG : HasCircleMeanOn G (ball b r) := by
      intro x t ht hcl
      rw [show G = H + fun _ => m by rfl,circleAverage_add hc.continuousOn.circleIntegrable' continuous_const.continuousOn.circleIntegrable',
        hh x t ht (hcl.trans hD),circleAverage_const]
      rfl
    have H₁ (w : ℂ) (hw : w ∈ ball b r) : canonicalPotential μ w ≤ (G w:EReal) :=
      (potential_shift_le_iff _ _ m).mp (hm w (subset_closure (hD hw)))
    have H₂ : canonicalPotential μ b = (G b:EReal) :=
      (shift_eq_iff _ _ m).mp ((hm b h.1).antisymm h.2)
    have hconst := canonicalPotential_harmonic_contact (hc.add continuous_const)
      isOpen_ball (convex_ball _ _).isPreconnected hG H₁ (mem_ball_self hr) H₂
    apply mem_of_superset (ball_mem_nhds b hr)
    exact fun w hw => ⟨subset_closure (hD hw), ((shift_eq_iff _ _ m).mpr (hconst w hw)).ge⟩
  have hu : A = univ := (show IsClopen A from ⟨closed,hopen⟩).eq_univ ⟨a,ha,hme.le⟩
  obtain ⟨R,hR⟩ := hb.closure.exists_norm_le
  have hall (w : ℂ) : w ∈ closure D := (show w ∈ A from hu ▸ mem_univ w).1
  have H := hR ((|R|+1:ℝ):ℂ) (hall _)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |R|+1)] at H
  linarith [le_abs_self R]

end ZeroEvolution
