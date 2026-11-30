/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferJets

noncomputable section
open Polynomial Finset Complex Metric
namespace ZeroEvolution

private theorem taylor_norm_cauchy (Q : ℂ[X]) (w : ℂ) {b M : ℝ} (hb : 0 < b)
    (hQ : ∀ z ∈ sphere w b, ‖Q.eval z‖ ≤ M) (j : ℕ) :
    ‖(taylor w Q).coeff j‖ ≤ M/b^j := by
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hb Q.differentiable.diffContOnCl hQ
  rw [← eval_iterated_derivative] at hd
  dsimp only at hd
  have hf := congrArg (fun f : ℂ[X] → ℂ[X] => (f Q).eval w) (factorial_smul_hasseDeriv (R:=ℂ) (k:=j))
  change (j.factorial • hasseDeriv j Q).eval w = (derivative^[j] Q).eval w at hf
  rw [nsmul_eq_mul, eval_mul, eval_natCast, ← taylor_coeff] at hf
  rw [← hf, norm_mul, Complex.norm_natCast] at hd
  rw [le_div_iff₀ (pow_pos hb _)]
  have h := (le_div_iff₀ (pow_pos hb _)).mp hd
  have hfac : 0 < (j.factorial:ℝ) := by positivity
  nlinarith

/-- Cauchy's estimates for the symbol and output polynomial convert a
disk bound for the entire symbol to a finite-operator inequality. -/
theorem auxiliaryDerivative_cauchy {N : ℕ} (hN : 0 < N) (m : ℕ) (h : ℝ) (x d : ℂ)
    (hd : d ≠ 0) {Q : ℂ[X]} (hqdeg : Q.natDegree ≤ N) {b L M K : ℝ}
    (hb : 0 < b) (hL : 0 < L) (hbL : 2 ≤ b*L) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hQ : ∀ z ∈ sphere (x+d) b, ‖Q.eval z‖ ≤ M)
    (hS : ∀ ξ ∈ sphere (0:ℂ) (L*N), ‖transferSymbol N m h d ξ‖ ≤ K) :
    ‖auxiliaryDerivative m x d (heat N h Q)‖ ≤ 2*(M*K) := by
  rw [auxiliaryDerivative_eq_jet_sum _ _ _ _ hd hqdeg]
  apply (norm_sum_le ..).trans
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hS' : Differentiable ℂ (transferSymbol N m h d) := by unfold transferSymbol; fun_prop
  have ht (j : ℕ) (hj : j ∈ range (N+1)) :
      ‖(taylor (x+d) Q).coeff j * iteratedDeriv j (transferSymbol N m h d) 0‖ ≤
        (1/2:ℝ)^j*(M*K) := by
    have hj' : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
    have hfac : (j.factorial : ℝ) ≤ (N:ℝ)^j := by
      exact_mod_cast (j.factorial_le_pow.trans (Nat.pow_le_pow_left hj' j))
    have hjet := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (mul_pos hL hn)
      hS'.diffContOnCl hS
    have hinv : 1/(b*L) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hbL
    rw [norm_mul]
    calc
      _ ≤ M/b^j * ((N^j*K)/(L*N)^j) := by
        gcongr
        · exact taylor_norm_cauchy Q _ hb hQ j
        · exact hjet.trans (by gcongr)
      _ = (1/(b*L))^j*(M*K) := by rw [div_pow, mul_pow, mul_pow]; field_simp <;> simp
      _ ≤ _ := by gcongr
  apply (sum_le_sum ht).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (mul_nonneg hM hK)

/-- The disk comparison of §4 for a polynomial prepared at degree N. The
constant is explicit, independent of N and D, and allows arbitrary roots. -/
theorem auxiliary_heat_disk_comparison {N : ℕ} (hN : 0 < N) {P : ℂ[X]} (hp : P.natDegree = N)
    {h r D : ℝ} (hh : 0 < h) (hr : 0 < r) (hD : 1 ≤ D) (hrD : r < D)
    (hDL : 40*h*(4/r) ≤ D) (hNlarge : 4*h ≤ D^2*N) (w₀ u : ℂ) (hu : ‖u‖ ≤ r/2)
    {M : ℝ} (hM : 0 ≤ M) (hq : ∀ z ∈ closedBall w₀ r, ‖(heat N (-h) P).eval z‖ ≤ M) :
    let L := 4/r
    let m := ⌊D^2*N/(2*h)⌋₊
    let x := w₀+((D:ℂ)+u)/2
    let d := (u-(D:ℂ))/2
    ‖auxiliaryDerivative m x d P‖ ≤
      4*M*Real.exp ((32*h*L+512*h^2*L^3+2*h^2*L^2+3*h*r*L^2)*N/D) := by
  dsimp only
  let L := 4/r
  let m := ⌊D^2*N/(2*h)⌋₊
  let x := w₀+((D:ℂ)+u)/2
  let d := (u-(D:ℂ))/2
  let K := 2*Real.exp ((32*h*L+512*h^2*L^3+2*h^2*L^2+3*h*r*L^2)*N/D)
  let Q := heat N (-h) P
  have hQ : Q.natDegree ≤ N := (heat_natDegree hp _).le
  have hx : x+d = w₀+u := by dsimp [x,d]; ring
  have hd : d ≠ 0 := by
    apply div_ne_zero _ two_ne_zero
    apply sub_ne_zero.mpr
    rintro rfl
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hD)] at hu
    linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hc := auxiliaryDerivative_cauchy hN m h x d hd hQ (b := r/2) (L := L) (K := K)
    (by positivity) hL (by dsimp [L]; field_simp; linarith) hM (by dsimp [K]; positivity)
    (fun z hz => hq z (by
      rw [hx, mem_sphere, dist_eq_norm] at hz
      rw [mem_closedBall, dist_eq_norm]
      have := norm_add_le (z-(w₀+u)) u
      rw [show z-(w₀+u)+u = z-w₀ by ring, hz] at this
      linarith))
    (fun ξ hξ => transferSymbol_bound hN hh hL.le hr.le hD hrD.le hDL hNlarge rfl
      (by linarith : ‖u‖ ≤ r) (by simpa [mem_sphere] using hξ.le))
  have hinv : heat N h Q = P := by simpa [Q] using heat_inverse (-(h:ℂ)) hp.le
  rw [hinv] at hc
  exact hc.trans_eq (by dsimp [K,L]; ring)

end ZeroEvolution
