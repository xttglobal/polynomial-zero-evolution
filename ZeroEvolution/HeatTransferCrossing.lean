/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

noncomputable section
open Set Real Complex
namespace ZeroEvolution

/-- A continuous scalar path crossing two levels has a subarc between those
levels whose entire image stays in the intervening closed interval. -/
private theorem crossing_interval {θ : ℝ → ℝ} (hθ : Continuous θ) {a b l u : ℝ}
    (hab : a ≤ b) (hl : θ a ≤ l) (hlu : l < u) (hu : u ≤ θ b) :
    ∃ s t, s < t ∧ θ s = l ∧ θ t = u ∧ ∀ v ∈ Icc s t, θ v ∈ Icc l u := by
  let B := Icc a b ∩ θ ⁻¹' {u}
  have hBc : IsCompact B := isCompact_Icc.inter_right (isClosed_singleton.preimage hθ)
  obtain ⟨t₀,ht,ht'⟩ := intermediate_value_Icc hab hθ.continuousOn
    (show u ∈ Icc (θ a) (θ b) from ⟨hl.trans hlu.le, hu⟩)
  obtain ⟨t,htB,htmin⟩ := hBc.exists_isMinOn (show B.Nonempty from ⟨t₀,ht,ht'⟩) continuous_id.continuousOn
  obtain ⟨⟨hat,htb⟩,(htv : θ t = u)⟩ := htB
  let A := Icc a t ∩ θ ⁻¹' {l}
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage hθ)
  obtain ⟨s₀,hs,hs'⟩ := intermediate_value_Icc hat hθ.continuousOn
    (show l ∈ Icc (θ a) (θ t) from ⟨hl,htv ▸ hlu.le⟩)
  obtain ⟨s,hsA,hsmax⟩ := hAc.exists_isMaxOn (show A.Nonempty from ⟨s₀,hs,hs'⟩) continuous_id.continuousOn
  obtain ⟨⟨has,hst⟩,(hsv : θ s = l)⟩ := hsA
  refine ⟨s,t,lt_of_le_of_ne hst (fun e => hlu.ne (hsv.symm.trans (e ▸ htv))),hsv,htv,?_⟩
  rintro v ⟨hsv',hvt⟩
  constructor
  · by_contra! h
    obtain ⟨q,hq,he⟩ := intermediate_value_Icc hvt hθ.continuousOn
      (show l ∈ Icc (θ v) (θ t) from ⟨h.le,htv ▸ hlu.le⟩)
    have hm : q ≤ s := hsmax (show q ∈ A from ⟨⟨has.trans (hsv'.trans hq.1),hq.2⟩,he⟩)
    have eq := le_antisymm hq.1 (hm.trans hsv')
    exact h.ne (eq ▸ he)
  · by_contra! h
    obtain ⟨q,hq,he⟩ := intermediate_value_Icc hsv' hθ.continuousOn
      (show u ∈ Icc (θ s) (θ v) from ⟨hsv ▸ hlu.le,h.le⟩)
    have hm : t ≤ q := htmin (show q ∈ B from ⟨⟨has.trans hq.1,(hq.2.trans hvt).trans htb⟩,he⟩)
    have eq := le_antisymm hq.2 (hvt.trans hm)
    exact h.ne (he.symm.trans (congrArg θ eq))

private theorem between_closed_sides {γ : ℝ → ℂ} (hγ : Continuous γ) {s t R : ℝ}
    (hst : s < t) (hs : R ≤ ‖γ s‖ ∧ 0 < (γ s).im)
    (ht : R ≤ ‖γ t‖ ∧ (γ t).im < 0)
    (hgap : ∀ v ∈ Icc s t, R ≤ ‖γ v‖ → (γ v).im ≠ 0) :
    ∃ a b, a < b ∧ ‖γ a‖ = R ∧ 0 < (γ a).im ∧ ‖γ b‖ = R ∧ (γ b).im < 0 ∧
      ∀ v ∈ Icc a b, ‖γ v‖ ≤ R := by
  let D := {v : ℝ | R ≤ ‖γ v‖}
  have hD : IsClosed D := isClosed_le continuous_const hγ.norm
  let B := (Icc s t ∩ D) ∩ {v : ℝ | (γ v).im ≤ 0}
  have hB : IsCompact B := (isCompact_Icc.inter_right hD).inter_right
    (isClosed_le (continuous_im.comp hγ) continuous_const)
  obtain ⟨b,hb,hmin⟩ := hB.exists_isMinOn
    (show B.Nonempty from ⟨t,⟨⟨hst.le,le_rfl⟩,ht.1⟩,ht.2.le⟩) continuous_id.continuousOn
  obtain ⟨⟨hbt,hbr⟩,hbi⟩ := hb
  have hbi' : (γ b).im < 0 := lt_of_le_of_ne hbi (hgap _ hbt hbr)
  let A := (Icc s b ∩ D) ∩ {v : ℝ | 0 ≤ (γ v).im}
  have hA : IsCompact A := (isCompact_Icc.inter_right hD).inter_right
    (isClosed_le continuous_const (continuous_im.comp hγ))
  obtain ⟨a,ha,hmax⟩ := hA.exists_isMaxOn
    (show A.Nonempty from ⟨s,⟨⟨le_rfl,hbt.1⟩,hs.1⟩,hs.2.le⟩) continuous_id.continuousOn
  obtain ⟨⟨hat,har⟩,hai⟩ := ha
  have hai' : 0 < (γ a).im := lt_of_le_of_ne hai (hgap _ ⟨hat.1,hat.2.trans hbt.2⟩ har).symm
  have hab : a < b := lt_of_le_of_ne hat.2 (by rintro rfl; linarith)
  have hsub : Ioo a b ⊆ {v : ℝ | ‖γ v‖ ≤ R} := by
    rintro v ⟨hav,hvb⟩
    change ‖γ v‖ ≤ R
    by_contra! hn
    by_cases hi : 0 ≤ (γ v).im
    · exact hav.not_ge (hmax (show v ∈ A from ⟨⟨⟨hat.1.trans hav.le,hvb.le⟩,hn.le⟩,hi⟩))
    · exact hvb.not_ge (hmin (show v ∈ B from ⟨⟨⟨hat.1.trans hav.le,hvb.le.trans hbt.2⟩,hn.le⟩,le_of_not_ge hi⟩))
  have hclosure := closure_minimal hsub (isClosed_le hγ.norm continuous_const)
  rw [closure_Ioo hab.ne] at hclosure
  exact ⟨a,b,hab,le_antisymm (hclosure ⟨le_rfl,hab.le⟩) har,hai',
    le_antisymm (hclosure ⟨hab.le,le_rfl⟩) hbr,hbi',hclosure⟩

/-- Loop-to-disk-arc extraction without transversality. θ is the continuous
argument lift about the real pole p, increasing by one turn per period.
If the left ray can only be crossed inside the disk, a subarc of the given
loop joins the top and bottom semicircles inside the closed disk. -/
theorem enclosing_loop_disk_crossing {γ : ℝ → ℂ} {θ ρ : ℝ → ℝ} {R p : ℝ}
    (hγ : Continuous γ) (hθ : Continuous θ) (hwind : ∀ v, θ (v+1) = θ v+2*Real.pi)
    (hρ : ∀ v, 0 < ρ v)
    (hRe : ∀ v, (γ v).re = p + ρ v * Real.cos (θ v))
    (hIm : ∀ v, (γ v).im = ρ v * Real.sin (θ v))
    (hR : R ≤ p) (hgate : ∀ v, (γ v).re ≤ p → (γ v).im = 0 → ‖γ v‖ < R) :
    ∃ a b, a < b ∧ ‖γ a‖ = R ∧ 0 < (γ a).im ∧ ‖γ b‖ = R ∧ (γ b).im < 0 ∧
      ∀ v ∈ Icc a b, ‖γ v‖ ≤ R := by
  have hw (n : ℕ) : θ n = θ 0 + n*(2*Real.pi) ∧ θ (-(n:ℝ)) = θ 0-n*(2*Real.pi) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have H := hwind (-((n:ℝ)+1))
      rw [show -((n:ℝ)+1)+1 = -n by ring, ih.2] at H
      rw [Nat.cast_succ, hwind, ih.1]
      constructor <;> linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((|θ 0|+2*Real.pi)/(2*Real.pi))
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨a,b,hab,ha,hb,hθI⟩ := crossing_interval hθ (a := -(n:ℝ)) (b := n)
    (l := Real.pi/2) (u := Real.pi+Real.pi/2) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    (by rw [(hw _).2]; linarith [le_abs_self (θ 0),Real.pi_pos])
    (by linarith [Real.pi_pos]) (by rw [(hw _).1]; linarith [neg_abs_le (θ 0),Real.pi_pos])
  have h₁ : (γ a).re = p ∧ (γ a).im = ρ a := by simp [hRe,hIm,ha]
  have h₂ : (γ b).re = p ∧ (γ b).im = -ρ b := by simp [hRe,hIm,hb,Real.cos_add,Real.sin_add]
  apply between_closed_sides hγ hab
    ⟨(hR.trans_eq h₁.1.symm).trans (Complex.re_le_norm _),h₁.2 ▸ hρ _⟩
    ⟨(hR.trans_eq h₂.1.symm).trans (Complex.re_le_norm _),h₂.2 ▸ neg_lt_zero.mpr (hρ _)⟩
  intro v hv hn hzero
  apply hn.not_gt (hgate v _ hzero)
  rw [hRe]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hρ v).le
    (Real.cos_nonpos_of_pi_div_two_le_of_le (hθI v hv).1 (hθI v hv).2))

end ZeroEvolution
