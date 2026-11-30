/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

noncomputable section
open Complex Real Filter Set Finset Polynomial
open scoped Topology
namespace ZeroEvolution

def polynomialHeatIntegrand (P : ℂ[X]) (w : ℂ) (k : ℝ) (z : ℂ) :=
  P.eval z * Complex.exp (k*(z-w)^2)

private theorem polynomial_growth (P : ℂ[X]) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, ∀ s : ℝ, 1 ≤ s →
    ‖z‖ ≤ 2*s → ‖P.eval z‖ ≤ A*s^P.natDegree := by
  let n := P.natDegree
  refine ⟨∑ i ∈ range (n+1), ‖P.coeff i‖*2^i,by positivity,fun z s hs hz => ?_⟩
  rw [eval_eq_sum_range' (p := P) (show P.natDegree < n+1 by dsimp [n]; omega),sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖z‖^i ≤ (2*s)^i := by gcongr
    _ ≤ 2^i*s^P.natDegree := by rw [mul_pow]; gcongr; exact (mem_range.mp hi : i<n+1) |> Nat.le_of_lt_succ

theorem quadratic_strip {d : ℂ} {y : ℝ} (hd : 4*‖d‖ ≤ |y|) :
    ((d+(y:ℂ)*I)^2).re ≤ -(y^2)/2 := by
  have hr := Complex.abs_re_le_norm d
  have hi := Complex.abs_im_le_norm d
  have hab := abs_add_le (d.im+y) (-d.im)
  rw [show d.im+y+-d.im=y by ring,abs_neg] at hab
  have h₁ : |d.re| ≤ |y|/4 := by linarith
  have h₂ : 3*|y|/4 ≤ |d.im+y| := by linarith
  have ha := sq_le_sq₀ (abs_nonneg d.re) (by positivity : 0 ≤ |y|/4) |>.mpr h₁
  have hb := sq_le_sq₀ (by positivity : 0 ≤ 3*|y|/4) (abs_nonneg (d.im+y)) |>.mpr h₂
  simp only [sq_abs] at ha hb
  rw [sq,Complex.mul_re]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  nlinarith [sq_abs y]

/-- The primitive changes by a quantity tending to zero when a vertical heat
tail is replaced by any of its horizontal or vertical translations. -/
theorem heatPrimitive_tail_translation {P : ℂ[X]} {w c : ℂ} {k : ℝ} (hk : 0 < k)
    {F : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (polynomialHeatIntegrand P w k z) z) :
    Tendsto (fun y : ℝ => F (c+y*I) - F (w+y*I)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨A,hA,hP⟩ := polynomial_growth P
  let d := c-w
  have hdec := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (half_pos hk) (P.natDegree:ℝ)
  simp only [Real.rpow_natCast] at hdec
  have hbound := hdec.const_mul (A*‖d‖)
  simp only [mul_zero] at hbound
  apply squeeze_zero_norm' _ hbound
  have htop : Tendsto (fun y : ℝ => |y|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop (E := ℝ)
  filter_upwards [htop.eventually_ge_atTop 1,htop.eventually_ge_atTop (4*‖d‖),
    htop.eventually_ge_atTop (‖w‖+‖d‖)] with y hy hy₁ hy₂
  let g (t : ℝ) := w+y*I+(t:ℂ)*d
  have hg (t : ℝ) : HasDerivAt g d t := by
    simpa [g] using (Complex.ofRealCLM.hasDerivAt.mul_const d).const_add (w+y*I)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F ∘ g)
    (fun t _ => ((hF _).comp t (hg t)).hasDerivWithinAt)
    (C := (A*‖d‖) * (|y|^P.natDegree*Real.exp (-(k/2)*y^2))) (fun t ht => by
      have hd : ‖(t:ℂ)*d‖ ≤ ‖d‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
      have hs := quadratic_strip (d := (t:ℂ)*d) (y := y) (by linarith)
      have he : g t-w = (t:ℂ)*d+(y:ℂ)*I := by dsimp [g];ring
      have hn : ‖g t‖ ≤ 2*|y| := by
        apply (norm_add_le _ _).trans
        have hm := norm_add_le w ((y:ℂ)*I)
        simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hm
        linarith
      have hf := hP (g t) |y| hy hn
      rw [polynomialHeatIntegrand, norm_mul,norm_mul,Complex.norm_exp, Complex.re_ofReal_mul,he]
      calc
        _ ≤ (A*|y|^P.natDegree)*Real.exp (-(k/2)*y^2)*‖d‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply mul_le_mul hf _ (Real.exp_pos _).le (by positivity)
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hs hk.le]
        _ = _ := by ring)
  have hsum : w+(y:ℂ)*I+(c-w) = c+(y:ℂ)*I := by ring
  simpa [g,d,hsum] using hh

end ZeroEvolution
