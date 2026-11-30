/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferCanonicalRates
import ZeroEvolution.TightnessTaylor

noncomputable section
open MeasureTheory Filter Metric Set Real Polynomial
open scoped Topology
namespace ZeroEvolution

/-- The half-disk Taylor inequality identifies the direction needed for the
derivative lower bound at the center. Both profiles are polynomial
limits with the original input normalization, even with roots escaping to infinity. -/
theorem divided_tail_le_derivative_limit {d k : ℕ → ℕ} {P : ℕ → ℂ[X]} (w : ℂ)
    {σ τ : FiniteMeasure PoleSphere} {c b : ℝ}
    (hp : ∀ n, P n ≠ 0) (hdeg : ∀ n, (P n).natDegree ≤ d n) (hd : Tendsto d atTop atTop)
    (hQ : ∀ n, macDerivative (k n) (P n) ≠ 0) (hT : ∀ n, taylorTail (P n) w (k n) ≠ 0)
    (hσ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (macDerivative (k n) (P n)))) atTop (𝓝 σ))
    (hτ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (taylorTail (P n) w (k n)))) atTop (𝓝 τ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (macDerivative (k n) (P n))) atTop (𝓝 c))
    (hb : Tendsto (fun n => logOffset (d n) (P n) (taylorTail (P n) w (k n))) atTop (𝓝 b)) :
    canonicalPotential (finitePoles τ) 0 + (b:EReal) ≤ canonicalPotential (finitePoles σ) w+(c:EReal) := by
  by_contra! hh
  obtain ⟨s,hvs,hsg⟩ := EReal.exists_between_coe_real hh
  obtain ⟨a,hva,has⟩ := EReal.exists_between_coe_real hvs
  have has' : a < s := EReal.coe_lt_coe_iff.mp has
  have hQdeg (n : ℕ) : (macDerivative (k n) (P n)).natDegree ≤ d n := by
    rw [macDerivative_natDegree]
    exact (Nat.sub_le _ _).trans (hdeg n)
  have hTdeg (n : ℕ) : (taylorTail (P n) w (k n)).natDegree ≤ d n :=
    ((taylor_piece_bounds (P n) w (k n) _ (Or.inr (Or.inl rfl))).1).trans (hdeg n)
  obtain ⟨r,hr,hv⟩ := canonical_exponential_rate hp hQ hd hQdeg hσ hc hva
  apply hsg.not_ge
  apply canonical_le_exponential_rate hp hT hd hTdeg hτ hb
  refine ⟨r/2,half_pos hr,?_⟩
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).atTop_mul_const (sub_pos.mpr has')
  filter_upwards [hv,ht.eventually_ge_atTop (log 2)] with n hn hlog
  intro z hz
  have hM := radialMahler_pos (hp n) zero_lt_one
  have hloc := taylorTail_half_disk (P := P n) (w := w) (k := k n) (z := z+w) hr
    (mul_nonneg hM.le (exp_nonneg ((d n:ℝ)*a))) (by simpa using hz)
    (fun y hy => hn y (sphere_subset_closedBall hy))
  rw [add_sub_cancel_right] at hloc
  have hscale : 2*exp ((d n:ℝ)*a) ≤ exp ((d n:ℝ)*s) := by
    change log 2 ≤ (d n:ℝ)*(s-a) at hlog
    rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,exp_le_exp]
    nlinarith only [hlog]
  calc _ ≤ 2*(radialMahler (P n) 1*exp ((d n:ℝ)*a)) := hloc
       _ = radialMahler (P n) 1*(2*exp ((d n:ℝ)*a)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hscale hM.le

end ZeroEvolution
