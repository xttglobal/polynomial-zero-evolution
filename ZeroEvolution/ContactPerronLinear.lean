/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPerronLattice
import Mathlib.Topology.Instances.RealVectorSpace

noncomputable section
open Filter Set Real Metric MeasureTheory InnerProductSpace
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

private theorem upperPerron_add_of_neg {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {z : ℂ} (hz : z ∈ Ω) {f g : ℂ →ᵇ ℝ}
    (hf : upperPerron Ω z (-f) = -upperPerron Ω z f)
    (hg : upperPerron Ω z (-g) = -upperPerron Ω z g) :
    upperPerron Ω z (f+g) = upperPerron Ω z f+upperPerron Ω z g ∧
    upperPerron Ω z (-(f+g)) = -upperPerron Ω z (f+g) := by
  have h₁ := upperPerron_subadditive ho hb hz f g
  have h₂ := upperPerron_subadditive ho hb hz (-f) (-g)
  rw [← neg_add,hf,hg] at h₂
  have h₃ := upperPerron_neg_le ho hb hz (f+g)
  constructor <;> linarith

/-- Every bounded continuous datum on an arbitrary bounded open set is
Perron resolutive. -/
theorem upperPerron_neg {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {z : ℂ} (hz : z ∈ Ω) (f : ℂ →ᵇ ℝ) : upperPerron Ω z (-f) = -upperPerron Ω z f := by
  have h₁ := upperPerron_neg_le ho hb hz f
  by_contra h
  let e := (upperPerron Ω z f + upperPerron Ω z (-f))/3
  have he : 0 < e := by dsimp [e]; rcases lt_or_gt_of_ne h with h|h <;> linarith
  obtain ⟨A,B,hA,hB,hclose⟩ := exists_supermean_difference_approximation hb f he
  let g := A-B
  have hB' := upperPerron_supermean_neg ho hb hz B hB
  have hg : upperPerron Ω z (-g) = -upperPerron Ω z g := by
    simpa only [g,sub_eq_add_neg] using (upperPerron_add_of_neg ho hb hz (f := A) (g := -B)
      (upperPerron_supermean_neg ho hb hz A hA) (by rw [neg_neg,hB',neg_neg])).2
  let C := BoundedContinuousFunction.const ℂ e
  have hC : upperPerron Ω z C = e := upperPerron_const ho hb hz e
  have ha : upperPerron Ω z f ≤ upperPerron Ω z (g+C) := upperPerron_mono ho hb hz fun x hx => by
    change f x ≤ A x-B x+e
    linarith [(abs_lt.mp (hclose x (frontier_subset_closure hx))).2]
  have hb' : upperPerron Ω z (-f) ≤ upperPerron Ω z (-g+C) := upperPerron_mono ho hb hz fun x hx => by
    change -f x ≤ -(A x-B x)+e
    linarith [(abs_lt.mp (hclose x (frontier_subset_closure hx))).1]
  have h₂ := upperPerron_subadditive ho hb hz g C
  have h₃ := upperPerron_subadditive ho hb hz (-g) C
  rw [hC] at h₂ h₃
  rw [hg] at h₃
  dsimp [e] at he h₂ h₃
  linarith

theorem upperPerron_add {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : ℂ}
    (hz : z ∈ Ω) (f g : ℂ →ᵇ ℝ) : upperPerron Ω z (f+g) = upperPerron Ω z f+upperPerron Ω z g :=
  (upperPerron_add_of_neg ho hb hz (upperPerron_neg ho hb hz f) (upperPerron_neg ho hb hz g)).1

theorem upperPerron_lipschitz {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : ℂ}
    (hz : z ∈ Ω) : LipschitzWith 1 (upperPerron Ω z) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  let C := BoundedContinuousFunction.const ℂ (dist f g)
  have he := upperPerron_const ho hb hz (dist f g)
  change upperPerron Ω z C = dist f g at he
  have h₁ : upperPerron Ω z f ≤ upperPerron Ω z (g+C) := upperPerron_mono ho hb hz fun x _ => by
    change f x ≤ g x+dist f g
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x
    change dist (f x) (g x) ≤ _ at h
    linarith [(abs_le.mp (by simpa [Real.dist_eq] using h : |f x-g x| ≤ dist f g)).2]
  have h₂ : upperPerron Ω z g ≤ upperPerron Ω z (f+C) := upperPerron_mono ho hb hz fun x _ => by
    change g x ≤ f x+dist f g
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x
    linarith [(abs_le.mp (by simpa [Real.dist_eq] using h : |f x-g x| ≤ dist f g)).1]
  rw [upperPerron_add ho hb hz,he] at h₁ h₂
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  constructor <;> linarith

/-- The continuous linear upper Perron functional evaluated at one pole. -/
def upperPerronLinear {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {z : ℂ} (hz : z ∈ Ω) : (ℂ →ᵇ ℝ) →L[ℝ] ℝ :=
  AddMonoidHom.toRealLinearMap
    { toFun := upperPerron Ω z
      map_zero' := upperPerron_const ho hb hz 0
      map_add' := upperPerron_add ho hb hz }
    (upperPerron_lipschitz ho hb hz).continuous

end ZeroEvolution
