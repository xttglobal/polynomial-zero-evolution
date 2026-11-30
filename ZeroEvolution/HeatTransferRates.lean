/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferDisk

noncomputable section
open Complex Filter Real Polynomial Metric Set
open scoped Topology
namespace ZeroEvolution

/-- A local exponential upper bound for the sequence on a fixed disk. This
predicate accommodates arbitrary scalar normalizations of the polynomials. -/
def LocalExponentialRate (degree : ℕ → ℕ) (scale : ℕ → ℝ) (f : ℕ → ℂ → ℂ) (w : ℂ) (c : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall w r, ‖f n z‖ ≤ scale n*Real.exp (degree n*c)

def distantSequence (h D : ℝ) (w : ℂ) (P : ℕ → ℂ[X]) (n : ℕ) (z : ℂ) : ℂ :=
  auxiliaryDerivative ⌊D^2*n/(2*h)⌋₊ (w+((D:ℂ)+(z-w))/2) (((z-w)-(D:ℂ))/2) (P n)

/-- Every local exponential upper rate for the heat outputs yields,
with arbitrarily small loss, a local rate for all sufficiently distant
auxiliary derivatives. The inner degree limit is always taken at fixed D. -/
theorem localExponentialRate_distant {P : ℕ → ℂ[X]} {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hp : ∀ n, (P n).natDegree=n) {scale : ℕ → ℝ} (hs : ∀ j, 0 ≤ scale j)
    {w : ℂ} {h c ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hc : LocalExponentialRate d scale (fun j z => (heat (d j) (-h) (P (d j))).eval z) w c) :
    ∀ᶠ D : ℝ in atTop, LocalExponentialRate d scale (fun j => distantSequence h D w P (d j)) w (c+ε) := by
  obtain ⟨r,hr,hQ⟩ := hc
  let L := 4/r
  let C := 32*h*L+512*h^2*L^3+2*h^2*L^2+3*h*r*L^2
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_gt_atTop r,
    eventually_ge_atTop (40*h*(4/r)), eventually_ge_atTop (2*C/ε)] with D hD hDr hD₁ hD₂
  have hD₀ := zero_lt_one.trans_le hD
  have hcD : C/D ≤ ε/2 := by
    rw [div_le_iff₀ hD₀]
    rw [div_le_iff₀ hε] at hD₂
    linarith
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hQ, hd.eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).eventually_ge_atTop (4*h/D^2),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).eventually_ge_atTop (2*Real.log 4/ε)] with j hn hn₀ hn₁ hn₂
  let n := d j
  change 0 < n at hn₀
  change 4*h/D^2 ≤ (n:ℝ) at hn₁
  change 2*Real.log 4/ε ≤ (n:ℝ) at hn₂
  intro z hz
  rw [div_le_iff₀ (by positivity)] at hn₁
  rw [div_le_iff₀ hε] at hn₂
  have hu : ‖z-w‖ ≤ r/2 := by simpa [mem_closedBall,dist_eq_norm] using hz
  have hb := auxiliary_heat_disk_comparison hn₀ (hp n) hh hr hD hDr hD₁ (by linarith)
    w (z-w) hu (mul_nonneg (hs j) (Real.exp_pos _).le) hn
  change ‖_‖ ≤ _ at hb
  apply hb.trans
  change 4*(scale j*Real.exp (n*c))*Real.exp (C*n/D) ≤ scale j*Real.exp (n*(c+ε))
  rw [show 4*(scale j*Real.exp (n*c))*Real.exp (C*n/D) = scale j*(4*Real.exp (n*c)*Real.exp (C*n/D)) by ring]
  apply mul_le_mul_of_nonneg_left _ (hs j)
  rw [show (4:ℝ) = Real.exp (Real.log 4) by rw [Real.exp_log (by norm_num)],
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hm := mul_le_mul_of_nonneg_right hcD (show (0:ℝ) ≤ n by positivity)
  rw [div_mul_eq_mul_div] at hm
  linarith [show (n:ℝ)*(c+ε)=n*c+n*ε by ring]

end ZeroEvolution
