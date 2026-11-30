/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPerronResolution

noncomputable section
open Filter Set Metric Real MeasureTheory InnerProductSpace
open scoped Topology BoundedContinuousFunction

namespace ZeroEvolution

theorem PerronMajorant.mono_boundary {Ω : Set ℂ} {f g : ℂ →ᵇ ℝ} {u : ℂ → ℝ}
    (hu : PerronMajorant Ω f u) (h : ∀ z ∈ frontier Ω, g z ≤ f z) : PerronMajorant Ω g u :=
  ⟨hu.lower,hu.lsc,hu.mean,fun x hx d hd => hu.boundary x hx d (hd.trans_le (h x hx))⟩

theorem PerronMajorant.const (Ω : Set ℂ) (c : ℝ) :
    PerronMajorant Ω (BoundedContinuousFunction.const ℂ c) (fun _ => c) := by
  refine ⟨⟨c,fun _ _ => le_rfl⟩,continuousOn_const.lowerSemicontinuousOn,
    fun x r _ _ => ⟨circleIntegrable_const _ _ _,(circleAverage_const ..).le⟩,?_⟩
  exact fun _ _ _ h => Eventually.of_forall fun _ => h.le

theorem PerronMajorant.add {Ω : Set ℂ} {f g : ℂ →ᵇ ℝ} {u v : ℂ → ℝ}
    (hu : PerronMajorant Ω f u) (hv : PerronMajorant Ω g v) : PerronMajorant Ω (f+g) (u+v) := by
  obtain ⟨A,hA⟩ := hu.lower
  obtain ⟨B,hB⟩ := hv.lower
  refine ⟨⟨A+B,fun x hx => add_le_add (hA x hx) (hB x hx)⟩,hu.lsc.add hv.lsc,?_,?_⟩
  · intro x r hr hD
    have hu' := hu.mean x r hr hD
    have hv' := hv.mean x r hr hD
    exact ⟨hu'.1.add hv'.1, by rw [circleAverage_add hu'.1 hv'.1]; exact add_le_add hu'.2 hv'.2⟩
  · intro x hx d hd
    let ε := (f x+g x-d)/3
    have he : 0 < ε := by change 0 < (_+_-d)/3; change d < f x+g x at hd; linarith
    filter_upwards [hu.boundary x hx (f x-ε) (by linarith),
      hv.boundary x hx (g x-ε) (by linarith)] with y h₁ h₂
    change d ≤ u y+v y
    dsimp [ε] at *; linarith

/-- The real-valued upper Perron functional for a bounded open set. -/
def upperPerron (Ω : Set ℂ) (z : ℂ) (f : ℂ →ᵇ ℝ) : ℝ :=
  ⨅ u : {u : ℂ → ℝ // PerronMajorant Ω f u}, u.val z

private theorem majorants_nonempty (Ω : Set ℂ) (f : ℂ →ᵇ ℝ) :
    Nonempty {u : ℂ → ℝ // PerronMajorant Ω f u} :=
  ⟨⟨fun _ => ‖f‖,(PerronMajorant.const Ω ‖f‖).mono_boundary fun x _ => f.apply_le_norm x⟩⟩

private theorem majorants_bddBelow {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {z : ℂ} (hz : z ∈ Ω) (f : ℂ →ᵇ ℝ) :
    BddBelow (range fun u : {u : ℂ → ℝ // PerronMajorant Ω f u} => u.val z) := by
  refine ⟨-‖f‖,?_⟩
  rintro _ ⟨⟨u,hu⟩,rfl⟩
  have h := (hu.add (PerronMajorant.const Ω ‖f‖)).nonneg ho hb (fun x _ => by
    change 0 ≤ f x+‖f‖; linarith [f.neg_norm_le_apply x]) hz
  change 0 ≤ u z+‖f‖ at h
  linarith

theorem upperPerron_le {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {z : ℂ} (hz : z ∈ Ω) {f : ℂ →ᵇ ℝ} {u : ℂ → ℝ} (hu : PerronMajorant Ω f u) :
    upperPerron Ω z f ≤ u z := ciInf_le (majorants_bddBelow ho hb hz f) ⟨u,hu⟩

theorem le_upperPerron {Ω : Set ℂ} {z : ℂ} {c : ℝ} {f : ℂ →ᵇ ℝ}
    (h : ∀ u : ℂ → ℝ, PerronMajorant Ω f u → c ≤ u z) : c ≤ upperPerron Ω z f := by
  letI := majorants_nonempty Ω f
  exact le_ciInf (fun u => h u.val u.property)

theorem upperPerron_neg_le {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : ℂ} (hz : z ∈ Ω)
    (f : ℂ →ᵇ ℝ) : -upperPerron Ω z (-f) ≤ upperPerron Ω z f := by
  apply le_upperPerron
  intro u hu
  rw [neg_le]
  apply le_upperPerron
  intro v hv
  have h := (hu.add hv).nonneg ho hb (fun x _ => by simp) hz
  change 0 ≤ u z+v z at h
  linarith

theorem upperPerron_mono {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : ℂ} (hz : z ∈ Ω)
    {f g : ℂ →ᵇ ℝ} (h : ∀ x ∈ frontier Ω, f x ≤ g x) : upperPerron Ω z f ≤ upperPerron Ω z g :=
  le_upperPerron fun _ hu => upperPerron_le ho hb hz (hu.mono_boundary h)

theorem upperPerron_const {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : ℂ} (hz : z ∈ Ω)
    (c : ℝ) : upperPerron Ω z (BoundedContinuousFunction.const ℂ c) = c := by
  apply le_antisymm (upperPerron_le ho hb hz (PerronMajorant.const Ω c))
  apply le_upperPerron
  intro u hu
  have h := (hu.add (PerronMajorant.const Ω (-c))).nonneg ho hb (fun x _ => by simp) hz
  change 0 ≤ u z + -c at h
  linarith

theorem upperPerron_subadditive {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : ℂ}
    (hz : z ∈ Ω) (f g : ℂ →ᵇ ℝ) :
    upperPerron Ω z (f+g) ≤ upperPerron Ω z f + upperPerron Ω z g := by
  rw [← sub_le_iff_le_add]
  apply le_upperPerron
  intro u hu
  rw [sub_le_comm]
  apply le_upperPerron
  intro v hv
  have h := upperPerron_le ho hb hz (hu.add hv)
  change _ ≤ u z + v z at h
  linarith

/-- Continuous supermean data have equal upper and lower Perron values. -/
theorem upperPerron_supermean_neg {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : ℂ}
    (hz : z ∈ Ω) (f : ℂ →ᵇ ℝ) (hf : SupermeanOn (f : ℂ → ℝ) Ω) :
    upperPerron Ω z (-f) = -upperPerron Ω z f := by
  obtain ⟨H,v,hneg,hupper,hlim,_,_,_⟩ := supermean_perron_approximation ho hb f hf
  have hl := upperPerron_le ho hb hz hneg
  have hu : upperPerron Ω z f ≤ H z := ge_of_tendsto' (hlim z) (fun n => upperPerron_le ho hb hz (hupper n))
  have he := upperPerron_neg_le ho hb hz f
  change upperPerron Ω z (-f) ≤ -H z at hl
  linarith

theorem ereal_upperPerron {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {a : ℂ} (ha : a ∈ Ω) (f : ℂ →ᵇ ℝ) :
    (upperPerron Ω a f : EReal) = ⨅ u : {u : ℂ → ℝ // PerronMajorant Ω f u}, (u.val a:EReal) := by
  apply le_antisymm (le_iInf fun u => EReal.coe_le_coe_iff.mpr (upperPerron_le ho hb ha u.property))
  by_contra! h
  obtain ⟨b,h₁,h₂⟩ := EReal.exists_between_coe_real h
  apply (EReal.coe_lt_coe_iff.mp h₁).not_ge
  apply le_upperPerron
  intro u hu
  exact EReal.coe_le_coe_iff.mp (h₂.le.trans (iInf_le (fun p : {v : ℂ → ℝ // PerronMajorant Ω f v} => (p.val a : EReal)) ⟨u,hu⟩))

end ZeroEvolution
