/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.PotentialMaximum
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set Filter Metric Real Complex MeasureTheory InnerProductSpace
open scoped Topology
namespace ZeroEvolution

theorem exterior_preconnected {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {z : ℂ | R < ‖z‖} := by
  let f (p : ℝ × ℝ) : ℂ := p.1*Complex.exp (p.2*I)
  have he : f '' (Ioi R ×ˢ (univ : Set ℝ)) = {z : ℂ | R < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨r,t⟩,h,rfl⟩
      have hr : R < r := h.1
      simpa [f,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hR.trans hr.le)]
        using hr
    · intro hz
      exact ⟨(‖z‖,z.arg),⟨hz,mem_univ _⟩,Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← he]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image f (by unfold f; fun_prop)

/-- A strict loss on an interior circle persists all the way to infinity
for a canonical potential bounded above by a mean-value function. -/
theorem exterior_circle_loss {μ : FiniteMeasure ℂ} {H : ℂ → ℝ} (hc : Continuous H)
    {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ) (hh : HasCircleMeanOn H {z | S < ‖z‖})
    (hle : ∀ z : ℂ, S ≤ ‖z‖ → canonicalPotential μ z ≤ (H z : EReal))
    (hloss : ∀ z : ℂ, ‖z‖ = S → canonicalPotential μ z ≤ ((H z-δ:ℝ):EReal))
    (w : ℂ) (hw : S < ‖w‖) : canonicalPotential μ w ≤ ((H w-δ:ℝ):EReal) := by
  let L (z : ℂ) := Real.log (max S ‖z‖) - Real.log S
  have hL : Continuous L := ((continuous_const.max continuous_norm).log (fun _ => (lt_max_of_lt_left hS).ne')).sub continuous_const
  have hε (ε : ℝ) (hε : 0 < ε) : canonicalPotential μ w ≤ ((H w-δ+ε*L w:ℝ):EReal) := by
    have hfar : Tendsto (fun x : ℝ => ε*(Real.log x-Real.log S)) atTop atTop :=
      (show Tendsto (fun x : ℝ => Real.log x-Real.log S) atTop atTop by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-Real.log S) Real.tendsto_log_atTop).const_mul_atTop hε
    obtain ⟨T,hT,hT'⟩ := ((eventually_gt_atTop ‖w‖).and (hfar.eventually_ge_atTop δ)).exists
    let D := {z : ℂ | S < ‖z‖ ∧ ‖z‖ < T}
    let G z := H z-δ+ε*L z
    have ho : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hb : Bornology.IsBounded D := (isBounded_ball (x := (0:ℂ)) (r := T)).subset (fun z hz => by simpa using hz.2)
    have hH : HasCircleMeanOn G D := by
      intro a r hr hD
      have hl : HarmonicOnNhd L D := by
        intro z hz
        have hn : z ≠ 0 := norm_pos_iff.mp (hS.trans hz.1)
        have hlog := (show AnalyticAt ℂ id z from analyticAt_id).harmonicAt_log_norm hn
        apply (harmonicAt_congr_nhds (f₂ := fun q : ℂ => Real.log ‖q‖-Real.log S) _).mpr (hlog.sub (harmonicAt_const _))
        exact (continuous_norm.continuousAt.eventually_const_lt hz.1).mono fun _ h => by simp [L,max_eq_right h.le]
      have hm := harmonic_circle_mean hl a r hr hD
      have h₁ := hh a r hr (hD.trans (fun _ ht => ht.1))
      change circleAverage ((H - fun _ => δ) + ε • L) a r = _
      rw [circleAverage_add (hc.sub continuous_const).continuousOn.circleIntegrable' (hL.const_smul ε).continuousOn.circleIntegrable',
        circleAverage_sub hc.continuousOn.circleIntegrable' continuous_const.continuousOn.circleIntegrable', circleAverage_const,
        circleAverage_smul, h₁, hm]
      rfl
    have hbound : ∀ z ∈ frontier D, canonicalPotential μ z ≤ (G z:EReal) := by
      intro z hz
      have hK : closure D ⊆ {q : ℂ | S ≤ ‖q‖ ∧ ‖q‖ ≤ T} :=
        closure_minimal (fun _ ht => ⟨ht.1.le,ht.2.le⟩) ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      have hk := hK (frontier_subset_closure hz)
      by_cases e : ‖z‖ = S
      · simpa [G,L,e] using hloss z e
      have eq : ‖z‖ = T := by
        by_contra h
        exact hz.2 (ho.interior_eq.symm ▸ (show z ∈ D from ⟨lt_of_le_of_ne hk.1 (Ne.symm e),lt_of_le_of_ne hk.2 h⟩))
      apply (hle z hk.1).trans
      apply EReal.coe_le_coe_iff.mpr
      dsimp [G,L]
      rw [eq,max_eq_right (hw.trans hT).le]
      linarith
    exact canonicalPotential_harmonic_boundary ((hc.sub continuous_const).add (continuous_const.mul hL))
      ho hb hH hbound w (subset_closure (show w ∈ D from ⟨hw,hT⟩))
  have ht : Tendsto (fun t : ℝ => ((H w-δ+t*L w : ℝ):EReal)) (𝓝[>] 0) (𝓝 ((H w-δ:ℝ):EReal)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa [Function.comp_def] using (continuous_coe_real_ereal.continuousAt.tendsto.comp
      (((continuous_id.continuousAt (x := (0:ℝ))).mul_const (L w)).const_add (H w-δ)).tendsto)
  exact ge_of_tendsto ht ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono fun t ht => hε t ht)

/-- Recovery at infinity for a bounded-above difference. Equality is
attained throughout the exterior of the comparison disk. -/
theorem exterior_equality_of_recovery {μ : FiniteMeasure ℂ} {H : ℂ → ℝ} (hc : Continuous H)
    {R : ℝ} (hR : 0 < R) (hh : HasCircleMeanOn H {z | R < ‖z‖})
    (hle : ∀ z : ℂ, R < ‖z‖ → canonicalPotential μ z ≤ (H z:EReal))
    {z : ℕ → ℂ} (hz : Tendsto (fun n => ‖z n‖) atTop atTop)
    (hrec : ∀ ε > 0, ∀ᶠ n in atTop, ((H (z n)-ε:ℝ):EReal) ≤ canonicalPotential μ (z n)) :
    ∀ w : ℂ, R < ‖w‖ → canonicalPotential μ w = (H w:EReal) := by
  let S := R+1
  have hS : R < S := by dsimp [S]; linarith
  let F (v : ℂ) := canonicalPotential μ v + ((-H v:ℝ):EReal)
  have hcF : UpperSemicontinuous F := fun v => UpperSemicontinuousAt.add' (canonicalPotential_upperSemicontinuous μ v)
    ((continuous_coe_real_ereal.comp hc.neg).continuousAt.upperSemicontinuousAt)
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
  have hn : (sphere (0:ℂ) S).Nonempty := ⟨(S:ℂ), by simp [mem_sphere,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans hS)]⟩
  obtain ⟨a,ha,hmax⟩ := (hcF.upperSemicontinuousOn _).exists_isMaxOn hn (isCompact_sphere _ _)
  have hnorm : ‖a‖ = S := by simpa [mem_sphere] using ha
  have hA : canonicalPotential μ a = (H a:EReal) := by
    by_contra e
    have he : canonicalPotential μ a < (H a:EReal) := lt_of_le_of_ne (hle a (hnorm ▸ hS)) e
    have hneg := EReal.add_lt_add_right_coe he (-H a)
    have hneg' : F a < 0 := by simpa only [F,← EReal.coe_add,add_neg_cancel,EReal.coe_zero] using hneg
    obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hneg'
    have hb₀ : b < 0 := by exact_mod_cast hb'
    have hsmall (v : ℂ) (hv : ‖v‖ = S) : canonicalPotential μ v ≤ ((H v-(-b):ℝ):EReal) := by
      have hm := hmax (show v ∈ sphere (0:ℂ) S by simpa [mem_sphere] using hv)
      simpa using (potential_shift_le_iff _ _ b).mp (hm.trans hb.le)
    obtain ⟨n,hn,hn'⟩ := ((hz.eventually_gt_atTop S).and (hrec (-b/2) (by linarith))).exists
    have hl := exterior_circle_loss hc (hR.trans hS) (neg_pos.mpr hb₀)
      (fun q r hr hd => hh q r hr (hd.trans fun _ h => hS.trans h))
      (fun q h => hle q (hS.trans_le h)) hsmall (z n) hn
    have H := EReal.coe_le_coe_iff.mp (hn'.trans hl)
    linarith
  exact canonicalPotential_harmonic_contact hc (isOpen_lt continuous_const continuous_norm)
    (exterior_preconnected hR.le) hh hle (show R < ‖a‖ by rwa [hnorm]) hA

end ZeroEvolution
