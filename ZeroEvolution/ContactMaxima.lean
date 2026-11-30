/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TaylorRecovery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
open Filter Polynomial
open scoped Topology
namespace ZeroEvolution

/-- Taking exponential-scale limits turns a triangle inequality into a maximum. -/
theorem normalized_triangle {ι : Type*} {l : Filter ι} [l.NeBot] {α : ι → ℝ}
    {a b c : ι → ℂ} {A B C : ℝ} (hα : Tendsto α l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 ≤ α i)
    (ha : Tendsto (fun i => ‖a i‖ ^ α i) l (𝓝 A))
    (hb : Tendsto (fun i => ‖b i‖ ^ α i) l (𝓝 B))
    (hc : Tendsto (fun i => ‖c i‖ ^ α i) l (𝓝 C))
    (ht : ∀ᶠ i in l, ‖c i‖ ≤ ‖a i‖ + ‖b i‖) : C ≤ max A B := by
  have h₂ : Tendsto (fun i => (2:ℝ) ^ α i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).rpow hα (Or.inl two_ne_zero)
  apply le_of_tendsto_of_tendsto hc (by simpa using h₂.mul (ha.max hb))
  filter_upwards [hpos, ht] with i hi h
  calc
    _ ≤ (2 * max ‖a i‖ ‖b i‖) ^ α i := by
      apply Real.rpow_le_rpow (norm_nonneg _) _ hi
      linarith [le_max_left ‖a i‖ ‖b i‖, le_max_right ‖a i‖ ‖b i‖]
    _ = _ := by rw [Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _)),
      Real.rpow_max (norm_nonneg _) (norm_nonneg _) hi]

/-- The three pairwise maxima in §3 coincide for every subsequential
pointwise limit of the exponential-scale magnitudes, including zero limits. -/
theorem split_contact_maxima {ι : Type*} {l : Filter ι} [l.NeBot] {α : ι → ℝ}
    {a b c : ι → ℂ} {A B C : ℝ} (hα : Tendsto α l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 ≤ α i)
    (ha : Tendsto (fun i => ‖a i‖ ^ α i) l (𝓝 A))
    (hb : Tendsto (fun i => ‖b i‖ ^ α i) l (𝓝 B))
    (hc : Tendsto (fun i => ‖c i‖ ^ α i) l (𝓝 C))
    (hs : ∀ᶠ i in l, c i = a i + b i) :
    max A B = max A C ∧ max A B = max B C := by
  have hC := normalized_triangle hα hpos ha hb hc (hs.mono fun i h => h ▸ norm_add_le ..)
  have hA := normalized_triangle hα hpos hb hc ha (hs.mono fun i h => by
    simpa [h, add_sub_cancel_right, add_comm] using norm_sub_le (c i) (b i))
  have hB := normalized_triangle hα hpos ha hc hb (hs.mono fun i h => by
    simpa [h, add_sub_cancel_left, add_comm] using norm_sub_le (c i) (a i))
  grind

/-- The contact immediately applies to the low and high Taylor terms. -/
theorem taylor_contact_maxima {ι : Type*} {l : Filter ι} [l.NeBot]
    (P : ι → ℂ[X]) (k : ι → ℕ) (w : ℂ) (z : ι → ℂ) {α : ι → ℝ}
    (hα : Tendsto α l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 ≤ α i) {u v U : ℝ}
    (h₁ : Tendsto (fun i => ‖(taylorLow (P i) w (k i)).eval (z i-w)‖ ^ α i) l (𝓝 u))
    (h₂ : Tendsto (fun i => ‖(z i-w)^(k i) * (taylorTail (P i) w (k i)).eval (z i-w)‖ ^ α i)
      l (𝓝 v))
    (h₃ : Tendsto (fun i => ‖(P i).eval (z i)‖ ^ α i) l (𝓝 U)) :
    max u v = max u U ∧ max u v = max v U :=
  split_contact_maxima hα hpos h₁ h₂ h₃ (.of_forall fun i => taylor_split (P i) w (z i) (k i))

end ZeroEvolution
