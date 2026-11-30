/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferBound

noncomputable section
open Complex Real
namespace ZeroEvolution

/-- Full angular symbol with the inverse finite heat exponential. The variable
d is one half of the heat target minus the auxiliary atom. -/
def transferSymbol (N m : ℕ) (h : ℝ) (d ξ : ℂ) :=
  Complex.exp ((h:ℂ)*ξ^2/(2*N)-d*ξ)*(binomialExponential m).eval (d*ξ)

theorem transferSymbol_factor (N m : ℕ) (h : ℝ) (d ξ : ℂ) :
    transferSymbol N m h d ξ =
      Complex.exp (((h:ℂ)/(2*N)-d^2/m)*ξ^2) * correctedSymbol m (d*ξ) := by
  unfold transferSymbol correctedSymbol
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Cancellation of the quadratic part, with the rounding defect retained. -/
private theorem quadratic_defect {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    {D h r : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) {u : ℂ} (hu : ‖u‖ ≤ r) :
    ‖(h:ℂ)/(2*N)-((u-D)/2)^2/m‖ ≤
      (|2*h*m-D^2*N| + (N:ℝ)*(2*D*r+r^2))/(4*N*m) := by
  have hn' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (h:ℂ)/(2*N)-((u-D)/2)^2/m =
      (((2*h*m-D^2*N : ℝ):ℂ)+(N:ℂ)*(2*(D:ℂ)*u-u^2))/(4*N*m) := by
    push_cast
    field_simp
    ring
  rw [he, norm_div]
  have hd' : ‖(4:ℂ)*N*m‖ = 4*(N:ℝ)*m := by simp [norm_mul]
  rw [hd']
  gcongr
  apply (norm_add_le ..).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  gcongr
  apply (norm_sub_le ..).trans
  rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hD]
  gcongr

/-- Nonasymptotic disk bound for the full symbol when its defining m is the
rounded multiple of N from §4. -/
theorem transferSymbol_bound {N m : ℕ} (hN : 0 < N) {D h L r : ℝ}
    (hh : 0 < h) (hL : 0 ≤ L) (hr : 0 ≤ r) (hD : 1 ≤ D) (hrD : r ≤ D)
    (hDL : 40*h*L ≤ D) (hNlarge : 4*h ≤ D^2*N)
    (hm : m = ⌊D^2*N/(2*h)⌋₊) {u ξ : ℂ} (hu : ‖u‖ ≤ r) (hξ : ‖ξ‖ ≤ L*N) :
    ‖transferSymbol N m h ((u-D)/2) ξ‖ ≤
      2*Real.exp ((32*h*L+512*h^2*L^3+2*h^2*L^2+3*h*r*L^2)*N/D) := by
  have hD' := zero_lt_one.trans_le hD
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by positivity
  have hq : 0 ≤ D^2*N/(2*h) := by positivity
  have hf₁ : (m:ℝ) ≤ D^2*N/(2*h) := hm ▸ Nat.floor_le hq
  have hf₂ : D^2*N/(2*h) < (m:ℝ)+1 := hm ▸ Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at hf₁
  rw [div_lt_iff₀ (by positivity)] at hf₂
  have hlo : D^2*N ≤ 4*h*m := by linarith
  have hm' : 0 < (m:ℝ) := by by_contra! h'; nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le h']
  have hm₀ : 0 < m := by exact_mod_cast hm'
  have hround : |2*h*m-D^2*N| ≤ 2*h := by rw [abs_le]; constructor <;> linarith
  let d : ℂ := (u-D)/2
  have hd : ‖d‖ ≤ D := by
    dsimp [d]
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have h := norm_sub_le u (D:ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD'] at h
    linarith
  let V := D*L*N
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hz : ‖d*ξ‖ ≤ V := by rw [norm_mul]; dsimp [V]; rw [mul_assoc]; gcongr
  have hVm : V/(m:ℝ) ≤ 4*h*L/D := by
    rw [div_le_div_iff₀ hm' hD']
    dsimp [V]
    nlinarith [mul_le_mul_of_nonneg_right hlo hL]
  have hsmall : 10*V ≤ m := by
    have h' : 4*h*L/D ≤ 1/10 := (div_le_iff₀ hD').mpr (by linarith)
    have hb := (div_le_iff₀ hm').mp (hVm.trans h')
    linarith
  let ŵ := ‖(h:ℂ)/(2*N)-d^2/m‖
  have hquadr : ŵ * ‖ξ‖^2 ≤ (2*h^2*L^2 + 3*h*r*L^2)*N/D := by
    have hb := quadratic_defect (h := h) hN hm₀ hD'.le hr hu
    have hdpos : 0 < 4*(N:ℝ)*m := by positivity
    have hbd : ŵ*(4*N*m) ≤ 2*h + N*(2*D*r+r^2) :=
      ((le_div_iff₀ hdpos).mp hb).trans (add_le_add hround le_rfl)
    have hR : r^2 ≤ D*r := by nlinarith [mul_le_mul_of_nonneg_right hrD hr]
    have hX : ‖ξ‖^2 ≤ (L*N)^2 := by gcongr
    have hw : 0 ≤ ŵ := norm_nonneg _
    have h₁ : ŵ*(D^2*N^2) ≤ h*(2*h + 3*N*D*r) := by
      nlinarith [mul_le_mul_of_nonneg_left hlo (mul_nonneg hw hn0.le),
        mul_le_mul_of_nonneg_left hbd hh.le, mul_le_mul_of_nonneg_left hR (mul_nonneg hh.le hn0.le)]
    have h₂ : (2*h^2*L^2) ≤ (2*h^2*L^2)*N*D :=
      (le_mul_of_one_le_right (by positivity) hN').trans (le_mul_of_one_le_right (by positivity) hD)
    apply (mul_le_mul_of_nonneg_left hX hw).trans
    rw [le_div_iff₀ hD']
    apply le_of_mul_le_mul_right (a := D) _ hD'
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg L)]
  have hcorr : 4*((2+8*V^2/m)/m)*‖d*ξ‖ ≤ (32*h*L+512*h^2*L^3)*N/D := by
    apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4*((2+8*V^2/m)/m))).trans
    have he : 4*((2+8*V^2/m)/m)*V = 8*(V/m)+32*(V/m)^2*V := by ring
    rw [he]
    calc _ ≤ 8*(4*h*L/D)+32*(4*h*L/D)^2*V := by gcongr
         _ ≤ _ := by dsimp [V]; field_simp; nlinarith [mul_le_mul_of_nonneg_right hN' (show 0 ≤ 32*h*L*D by positivity)]
  rw [transferSymbol_factor, norm_mul]
  apply (mul_le_mul (Complex.norm_exp_le_exp_norm _) (correctedSymbol_bound hm₀ hV hsmall hz)
    (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [norm_mul, norm_pow, ← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.exp_add]
  gcongr
  change ŵ * ‖ξ‖^2 + _ ≤ _
  exact (add_le_add hquadr hcorr).trans_eq (by ring)

end ZeroEvolution
