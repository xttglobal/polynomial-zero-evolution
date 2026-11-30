/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HallHoDensity
import ZeroEvolution.PolynomialPotential

noncomputable section
open MeasureTheory Filter Set Metric Real Polynomial
open scoped Topology
namespace ZeroEvolution

def polynomialLogDeriv (A : ℂ[X]) (z : ℂ) := A.derivative.eval z/A.eval z

def polynomialWronskian (A B : ℂ[X]) := A.derivative*B-A*B.derivative

/-- The three omitted-value poles of a rational polynomial quotient. -/
def threeValueDensity (A B : ℂ[X]) (z : ℂ) :=
  ‖(polynomialWronskian A B).eval z‖*sqrt (‖A.eval z‖^2+‖B.eval z‖^2)/
    (‖A.eval z‖*‖B.eval z‖*‖(A+B).eval z‖)

theorem polynomial_eval_ae_ne_zero {P : ℂ[X]} (hp : P ≠ 0) : ∀ᵐ z : ℂ, P.eval z ≠ 0 := by
  have hr : ∀ᵐ z : ℂ, z ∉ P.roots.toFinset := by
    simpa only [ae_iff,not_not,Finset.setOf_mem] using P.roots.toFinset.finite_toSet.measure_zero (μ := volume)
  exact hr.mono fun z hz he => hz (by simpa using (mem_roots hp).mpr he)

/-- The logarithmic derivative costs at most a constant times the polynomial
degree in local area L¹, uniformly in its coefficients and root locations. -/
theorem polynomialLogDeriv_local_bound (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℂ[X],
    IntegrableOn (fun z => ‖polynomialLogDeriv A z‖) (closedBall 0 R) ∧
    (∫ z in closedBall (0:ℂ) R, ‖polynomialLogDeriv A z‖) ≤ A.natDegree*C := by
  obtain ⟨C,hC,hpole⟩ := reciprocal_pole_bound_on_disk R
  let D := closedBall (0:ℂ) R
  let M (s : Multiset ℂ) (z : ℂ) := (s.map (fun b => ‖(z-b)⁻¹‖)).sum
  have hm (s : Multiset ℂ) : IntegrableOn (M s) D ∧ (∫ z in D, M s z) ≤ s.card*C := by
    induction s using Multiset.induction_on with
    | empty => simp [M]
    | cons b s ih =>
      have he : M (b ::ₘ s) = fun z => ‖(z-b)⁻¹‖+M s z := by funext z; simp [M]
      rw [he,Multiset.card_cons,Nat.cast_add_one,add_mul,one_mul]
      exact ⟨(hpole b).1.add ih.1,by rw [integral_add (hpole b).1 ih.1,add_comm]; exact add_le_add ih.2 (hpole b).2⟩
  refine ⟨C,hC,fun A => ?_⟩
  by_cases hA : A = 0
  · simp [hA,polynomialLogDeriv]
  have hb : ∀ᵐ z : ℂ, ‖polynomialLogDeriv A z‖ ≤ M A.roots z := by
    filter_upwards [polynomial_eval_ae_ne_zero hA] with z hz
    rw [polynomialLogDeriv,(IsAlgClosed.splits A).eval_derivative_div_eval_of_ne_zero hz]
    simpa [M,Multiset.map_map,Function.comp_def,one_div] using norm_multiset_sum_le (A.roots.map (fun b => 1/(z-b)))
  have hi : IntegrableOn (fun z => ‖polynomialLogDeriv A z‖) D := (hm A.roots).1.mono' (by
    exact (A.derivative.continuous.measurable.div A.continuous.measurable).norm.aestronglyMeasurable) ((ae_restrict_of_ae hb).mono fun z hz => by simpa using hz)
  refine ⟨hi,(integral_mono_ae hi (hm A.roots).1 (ae_restrict_of_ae hb)).trans ?_⟩
  simpa [IsAlgClosed.card_roots_eq_natDegree] using (hm A.roots).2

/-- Away from the three exceptional fibers, the spherical density with three
simple poles is bounded by logarithmic derivatives of the three terms. -/
theorem threeValueDensity_le (A B : ℂ[X]) (z : ℂ) (ha : A.eval z ≠ 0) (hb : B.eval z ≠ 0)
    (hp : (A+B).eval z ≠ 0) : threeValueDensity A B z ≤
      ‖polynomialLogDeriv A z‖+‖polynomialLogDeriv B z‖+2*‖polynomialLogDeriv (A+B) z‖ := by
  let W := (polynomialWronskian A B).eval z
  let P := A+B
  have h₁ : W/(B.eval z*P.eval z) = polynomialLogDeriv P z-polynomialLogDeriv B z := by
    dsimp [W,P,polynomialWronskian,polynomialLogDeriv] at *
    simp only [eval_sub,eval_mul,eval_add,derivative_add] at *; field_simp; ring
  have h₂ : W/(A.eval z*P.eval z) = polynomialLogDeriv A z-polynomialLogDeriv P z := by
    dsimp [W,P,polynomialWronskian,polynomialLogDeriv] at *
    simp only [eval_sub,eval_mul,eval_add,derivative_add] at *; field_simp; ring
  have h₃ := norm_sub_le (polynomialLogDeriv P z) (polynomialLogDeriv B z)
  have h₄ := norm_sub_le (polynomialLogDeriv A z) (polynomialLogDeriv P z)
  rw [← h₁,norm_div,norm_mul] at h₃
  rw [← h₂,norm_div,norm_mul] at h₄
  have hs : sqrt (‖A.eval z‖^2+‖B.eval z‖^2) ≤ ‖A.eval z‖+‖B.eval z‖ :=
    (sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_nonneg (norm_nonneg (A.eval z)) (norm_nonneg (B.eval z))]⟩)
  have hA := norm_pos_iff.mpr ha
  have hB := norm_pos_iff.mpr hb
  have hP : 0 < ‖P.eval z‖ := norm_pos_iff.mpr hp
  change ‖W‖*_/(‖A.eval z‖*‖B.eval z‖*‖P.eval z‖) ≤ _
  calc _ ≤ ‖W‖*(‖A.eval z‖+‖B.eval z‖)/(‖A.eval z‖*‖B.eval z‖*‖P.eval z‖) := by gcongr
       _ = ‖W‖/(‖B.eval z‖*‖P.eval z‖)+‖W‖/(‖A.eval z‖*‖P.eval z‖) := by field_simp
       _ ≤ _ := by change _ ≤ _+_+2*‖polynomialLogDeriv P z‖; linarith

private theorem log_one_add_scale {x d : ℝ} (hx : 0 ≤ x) (hd : 1 ≤ d) : log (1+x) ≤ log d + x/d := by
  have hd' : 0 < d := by linarith
  have hp : 0 < 1+x/d := by positivity
  have h := log_le_log (by positivity : 0 < 1+x) (show 1+x ≤ d*(1+x/d) by field_simp; nlinarith)
  rw [log_mul hd'.ne' hp.ne'] at h
  linarith [log_le_sub_one_of_pos hp]

/-- After normalization by an ambient degree d the three-value logarithmic
error tends to zero in local L¹. -/
theorem threeValue_log_error_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (A B : ℕ → ℂ[X])
    (ha : ∀ i, A i ≠ 0) (hb : ∀ i, B i ≠ 0) (hp : ∀ i, A i+B i ≠ 0)
    (hda : ∀ i, (A i).natDegree ≤ d i) (hdb : ∀ i, (B i).natDegree ≤ d i) (R : ℝ) :
    Tendsto (fun i => (∫ z in closedBall (0:ℂ) R, log (1+threeValueDensity (A i) (B i) z))/(d i:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hld⟩ := polynomialLogDeriv_local_bound R
  let D := closedBall (0:ℂ) R
  let hvol := volume.real D
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have dlim : Tendsto (fun i => (d i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have ht : Tendsto (fun i => (hvol*log (d i)+4*C)/(d i:ℝ)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun i => log (d i)/(d i:ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp dlim
    have h := (hlog.const_mul hvol).add ((tendsto_const_nhds (x := 4*C)).div_atTop dlim)
    simpa [add_div,mul_div_assoc] using h
  apply squeeze_zero' _ _ ht
  · exact .of_forall fun i => div_nonneg (integral_nonneg fun z => log_nonneg (le_add_of_nonneg_right (by unfold threeValueDensity; positivity))) (by positivity)
  filter_upwards [hd.eventually_ge_atTop 1] with i hi
  let δ := (d i:ℝ)
  have hδ : 1 ≤ δ := by dsimp [δ]; exact_mod_cast hi
  have hpos : 0 < δ := by linarith
  let q (P : ℂ[X]) (z : ℂ) := ‖polynomialLogDeriv P z‖
  let T z := q (A i) z+q (B i) z+2*q (A i+B i) z
  have hT : IntegrableOn T D := ((hld _).1.add (hld _).1).add ((hld _).1.const_mul _)
  have hI : (∫ z in D, T z) ≤ 4*δ*C := by
    have h₁ : IntegrableOn (fun z => q (A i) z+q (B i) z) D := (hld _).1.add (hld _).1
    have h₂ : IntegrableOn (fun z => 2*q (A i+B i) z) D := (hld _).1.const_mul 2
    dsimp only [T]
    rw [integral_add h₁ h₂,integral_add (hld (A i)).1 (hld (B i)).1,integral_const_mul]
    have hpdeg := (natDegree_add_le (A i) (B i)).trans (max_le (hda i) (hdb i))
    have bound (P : ℂ[X]) (h : P.natDegree ≤ d i) : (∫ z in D, q P z) ≤ δ*C :=
      (hld P).2.trans (mul_le_mul_of_nonneg_right (by dsimp [δ]; exact_mod_cast h) hC)
    linarith [bound _ (hda i),bound _ (hdb i),bound _ hpdeg]
  let E z := log (1+threeValueDensity (A i) (B i) z)
  have hn (z : ℂ) : 0 ≤ E z := log_nonneg (le_add_of_nonneg_right (by unfold threeValueDensity; positivity))
  have hbnd : ∀ᵐ z ∂volume.restrict D, E z ≤ log δ+T z/δ := by
    filter_upwards [ae_restrict_of_ae (polynomial_eval_ae_ne_zero (ha i)),ae_restrict_of_ae (polynomial_eval_ae_ne_zero (hb i)),
      ae_restrict_of_ae (polynomial_eval_ae_ne_zero (hp i))] with z hz hz' hz''
    exact (log_one_add_scale (by unfold threeValueDensity; positivity) hδ).trans
      (add_le_add_right (div_le_div_of_nonneg_right (threeValueDensity_le _ _ z hz hz' hz'') hpos.le) _)
  have hu : IntegrableOn (fun z => log δ+T z/δ) D := (integrable_const _).add (hT.div_const _)
  have hei : IntegrableOn E D := hu.mono' (by apply Measurable.aestronglyMeasurable; unfold E threeValueDensity; fun_prop) (hbnd.mono fun z hz =>
    by simpa [Real.norm_eq_abs,abs_of_nonneg (hn z)] using hz)
  have hbnd' := integral_mono_ae hei hu hbnd
  rw [integral_add (integrable_const _) (hT.div_const _),integral_const,integral_div,smul_eq_mul,measureReal_restrict_apply_univ] at hbnd'
  apply div_le_div_of_nonneg_right _ hpos.le
  exact hbnd'.trans (add_le_add_right ((div_le_iff₀ hpos).mpr (by nlinarith only [hI] : (∫ z in D,T z) ≤ 4*C*δ)) _)

end ZeroEvolution
