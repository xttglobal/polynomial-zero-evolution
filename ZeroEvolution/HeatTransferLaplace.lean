/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferCanonicalRates
import ZeroEvolution.HeatTransferTails
import ZeroEvolution.TightnessPolynomialCompactness

noncomputable section
open Filter Set MeasureTheory Metric Real Polynomial Complex
open scoped Topology
namespace ZeroEvolution

theorem Prepares.input_exponential_rate {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hP : Prepares P μ)
    {z : ℂ} {s : ℝ} (hs : canonicalPotential μ z < (s:EReal)) :
    LocalExponentialRate id (fun n => radialMahler (P n) 1) (fun n z => (P n).eval z) z s := by
  have hscalar : Tendsto (fun n => logOffset n (P n) (P n)) atTop (𝓝 0) := by
    simp [logOffset]
  apply rate_from_disk_limits (c := 0) (fun n => (hP.1 n).1) tendsto_id (by simpa using hs)
  exact fun r hr => diskModulus_tendsto_weak (fun n => (hP.1 n).1) (fun n => (hP.1 n).1)
    (fun n => (hP.1 n).2.le) hP.2 hscalar z hr

/-- A common exponential bound on a compact set, uniform also in the target
of a continuous real weight. The input measure may have logarithmic poles. -/
theorem Prepares.compact_weighted_rate {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hP : Prepares P μ)
    {K : Set ℂ} (hK : IsCompact K) {H : ℂ × ℂ → ℝ} (hH : Continuous H)
    {w : ℂ} {s : ℝ} (hs : ∀ z ∈ K, canonicalPotential μ z + (H (z,w):EReal) < (s:EReal)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ closedBall w r, ∀ z ∈ K,
      ‖(P n).eval z‖*Real.exp (n*H (z,v)) ≤ radialMahler (P n) 1*Real.exp (n*s) := by
  let S : Set (ℂ × (ℂ × ℕ)) := {p | ‖(P p.2.2).eval p.1‖*Real.exp (p.2.2*H (p.1,p.2.1)) ≤
    radialMahler (P p.2.2) 1*Real.exp (p.2.2*s)}
  have hmem : S ∈ (𝓝ˢ K) ×ˢ ((𝓝 w) ×ˢ atTop) := by
    apply hK.mem_nhdsSet_prod_of_forall
    intro z hz
    have h₀ : canonicalPotential μ z < ((s-H (z,w):ℝ):EReal) := by
      rw [EReal.coe_sub,EReal.lt_sub_iff_add_lt (by simp) (by simp)]
      exact hs z hz
    obtain ⟨a,ha,haz⟩ := EReal.exists_between_coe_real h₀
    obtain ⟨r,hr,hp⟩ := hP.input_exponential_rate ha
    have hv : ∀ᶠ x : ℂ × ℂ in 𝓝 (z,w), a + H x < s :=
      (continuous_const.add hH).continuousAt.tendsto.eventually_lt_const (by
        change a+H (z,w)<s
        linarith [EReal.coe_lt_coe_iff.mp haz])
    rw [nhds_prod_eq] at hv
    obtain ⟨Z,hZ,W,hW,hcond⟩ := eventually_prod_iff.mp hv
    apply eventually_prod_iff.mpr
    let T (vn : ℂ × ℕ) := W vn.1 ∧ ∀ x ∈ closedBall z r,
      ‖(P vn.2).eval x‖ ≤ radialMahler (P vn.2) 1*Real.exp (vn.2*a)
    refine ⟨_,hZ.and (closedBall_mem_nhds z hr),T,eventually_prod_iff.mpr ⟨_,hW,_,hp,fun {_} hv {_} hn => And.intro hv hn⟩,?_⟩
    intro x hx vn hvn
    have h₁ := hvn.2 x hx.2
    have h₂ := hcond hx.1 hvn.1
    change ‖(P vn.2).eval x‖*Real.exp (vn.2*H (x,vn.1)) ≤ _
    calc
      _ ≤ (radialMahler (P vn.2) 1*Real.exp (vn.2*a))*Real.exp (vn.2*H (x,vn.1)) :=
        mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_assoc,← Real.exp_add,← mul_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left h₂.le (by positivity))) (radialMahler_pos (hP.1 _).1 zero_lt_one).le
  obtain ⟨Z,hZ,V,hV,hin⟩ := mem_prod_iff.mp hmem
  obtain ⟨W,hW,N,hN,hWN⟩ := mem_prod_iff.mp hV
  obtain ⟨r,hr,hrW⟩ := nhds_basis_closedBall.mem_iff.mp hW
  refine ⟨r,hr,?_⟩
  filter_upwards [hN] with n hn
  intro v hv z hz
  change (z,(v,n)) ∈ S
  exact hin ⟨subset_of_mem_nhdsSet hZ hz,hWN (show (v,n) ∈ W ×ˢ N from ⟨hrW hv,hn⟩)⟩

/-- Gaussian decay on a translated vertical tail, uniform in every input
of degree at most n and all targets in a unit disk. -/
theorem heat_weighted_tail {h : ℝ} (hh : 0 < h) (c w : ℂ) (s : ℝ) :
    ∀ᶠ y : ℝ in cocompact ℝ, ∀ n : ℕ, 0 < n → ∀ P : ℂ[X], P ≠ 0 → P.natDegree ≤ n →
      ∀ v ∈ closedBall w 1, ‖polynomialHeatIntegrand P v (n/(2*h)) (c+y*I)‖ ≤
        (radialMahler P 1*Real.exp (n*s))*Real.exp (-(1/(8*h))*y^2) := by
  have htop : Tendsto (fun y : ℝ => |y|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop (E := ℝ)
  filter_upwards [htop.eventually_ge_atTop 1,htop.eventually_ge_atTop ‖c‖,
    htop.eventually_ge_atTop (4*(‖c-w‖+1)),htop.eventually_ge_atTop (8*h*(4+|s|))]
    with y hy hcy hdy hlarge
  intro n hn P hp hd v hv
  have hvw : ‖v-w‖ ≤ 1 := by simpa [mem_closedBall,dist_eq_norm] using hv
  have hdv : ‖c-v‖ ≤ ‖c-w‖+1 := by
    exact (norm_sub_le_norm_sub_add_norm_sub c w v).trans (add_le_add le_rfl (by rwa [norm_sub_rev w v]))
  have hz := quadratic_strip (d := c-v) (y := y) (by linarith)
  rw [show c-v+(y:ℂ)*I = c+y*I-v by ring] at hz
  have hypos : 0 ≤ |y| := abs_nonneg _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb := offset_disk_upper (P := P) (Q := P) hn hp hp hd
    (r := 2*|y|) (by linarith) (z := c+y*I) (by
      apply (norm_add_le ..).trans
      simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs];linarith)
  simp only [logOffset,sub_self,zero_div,zero_add] at hb
  have hquad : 2+2*|y|+|s| ≤ y^2/(8*h) := by
    rw [le_div_iff₀ (by positivity)]
    have small : 2+2*|y|+|s| ≤ (4+|s|)*|y| := by
      nlinarith [mul_nonneg (abs_nonneg s) (sub_nonneg.mpr hy)]
    have hbig := mul_le_mul_of_nonneg_right hlarge hypos
    nlinarith [mul_le_mul_of_nonneg_right small (show 0 ≤ 8*h by positivity),sq_abs y]
  have hw : Real.log 2+Real.log (2*|y|) + ((c+y*I-v)^2).re/(2*h) ≤ s-y^2/(8*h) := by
    have hz' := div_le_div_of_nonneg_right hz (by positivity : 0 ≤ 2*h)
    have he : -(y^2)/2/(2*h) = -2*(y^2/(8*h)) := by field_simp;ring
    rw [he] at hz'
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2), Real.log_le_self (by positivity : 0 ≤ 2*|y|),neg_abs_le s]
  rw [polynomialHeatIntegrand,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
  apply (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans
  rw [mul_comm (Real.exp _) (radialMahler P 1),mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (radialMahler_pos hp zero_lt_one).le
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hn' (show 0 ≤ y^2/(8*h) by positivity)
  linarith [show (n:ℝ)/(2*h)*((c+y*I-v)^2).re = n*(((c+y*I-v)^2).re/(2*h)) by ring,
    show -(1/(8*h))*y^2 = -(y^2/(8*h)) by ring]

end ZeroEvolution
