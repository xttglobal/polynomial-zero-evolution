/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.DerivativeBarrier
import ZeroEvolution.ContactContour
import ZeroEvolution.HeatTransferCanonicalRates

noncomputable section
open Filter Set Metric MeasureTheory Polynomial Real
open scoped Topology
namespace ZeroEvolution

private theorem weighted_loop_bound {P : ℕ → ℂ[X]} {d k : ℕ → ℕ} {μ : FiniteMeasure ℂ}
    {w : ℂ} {a t : ℝ} (γ : EnclosingLoop 0)
    (hp : ∀ n, P n ≠ 0) (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun i => (k i : ℝ)/d i) atTop (𝓝 t))
    (hu : ∀ (x : ℂ) (b : ℝ), canonicalPotential μ x < (b:EReal) →
      LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (P n).eval z) x b)
    (ha : ∀ u, canonicalPotential μ (w+γ.path u) - ((t*log ‖γ.path u‖:ℝ):EReal) < (a:EReal)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ closedBall w r, ∀ u ∈ Icc (0:ℝ) 1,
      ‖(P n).eval (γ.path u+v)‖ ≤ (radialMahler (P n) 1*exp (d n*a))*‖γ.path u‖^(k n) := by
  let S : Set (ℝ × (ℂ × ℕ)) := {p | ‖(P p.2.2).eval (γ.path p.1+p.2.1)‖ ≤
    (radialMahler (P p.2.2) 1*exp (d p.2.2*a))*‖γ.path p.1‖^(k p.2.2)}
  have hS : S ∈ (𝓝ˢ (Icc (0:ℝ) 1)) ×ˢ ((𝓝 w) ×ˢ atTop) := by
    apply isCompact_Icc.mem_nhdsSet_prod_of_forall
    intro u _
    have hu' : canonicalPotential μ (w+γ.path u) < ((a+t*log ‖γ.path u‖:ℝ):EReal) := by
      rw [EReal.coe_add]
      exact (EReal.sub_lt_iff (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mp (ha u)
    obtain ⟨b,hux,hba⟩ := EReal.exists_between_coe_real hu'
    obtain ⟨r,hr,hbu⟩ := hu _ b hux
    let F := (𝓝 u) ×ˢ ((𝓝 w) ×ˢ (atTop : Filter ℕ))
    have h₁ : Tendsto (fun p : ℝ × (ℂ × ℕ) => p.1) F (𝓝 u) := tendsto_fst
    have h₂ : Tendsto (fun p : ℝ × (ℂ × ℕ) => p.2.1) F (𝓝 w) := tendsto_fst.comp tendsto_snd
    have h₃ : Tendsto (fun p : ℝ × (ℂ × ℕ) => p.2.2) F atTop := tendsto_snd.comp tendsto_snd
    have hg := (γ.smooth.continuous.tendsto u).comp h₁
    have hn (v : ℝ) : ‖γ.path v‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using γ.avoids v)
    have hx := (hg.add h₂).eventually (closedBall_mem_nhds (γ.path u+w) hr)
    have hl := ((ht.comp h₃).mul ((Real.continuousAt_log (hn u)).tendsto.comp hg.norm)).const_add a
    have hh := hl.eventually_const_lt (EReal.coe_lt_coe_iff.mp hba)
    change ∀ᶠ p in F, p ∈ S
    filter_upwards [hx,hh,h₃.eventually hbu,h₃.eventually (hd.eventually_gt_atTop 0)] with p hp₁ hp₂ hp₃ hp₄
    change b < a + ((k p.2.2:ℝ)/d p.2.2)*log ‖γ.path p.1‖ at hp₂
    change ‖(P p.2.2).eval _‖ ≤ _
    rw [add_comm (γ.path u)] at hp₁
    apply (hp₃ _ hp₁).trans
    have hdn : 0 < (d p.2.2 : ℝ) := by exact_mod_cast hp₄
    have he := mul_le_mul_of_nonneg_left hp₂.le hdn.le
    rw [mul_add,← mul_assoc,mul_div_cancel₀] at he
    · rw [mul_assoc,← Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hn p.1))),
        ← Real.exp_nat_mul,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (radialMahler_pos (hp _) zero_lt_one).le
    · exact hdn.ne'
  obtain ⟨U,hU,V,hV,hi⟩ := mem_prod_iff.mp hS
  obtain ⟨W,hW,N,hN,hi'⟩ := mem_prod_iff.mp hV
  obtain ⟨r,hr,hrW⟩ := nhds_basis_closedBall.mem_iff.mp hW
  refine ⟨r,hr,?_⟩
  filter_upwards [show ∀ᶠ n : ℕ in atTop, n ∈ N from hN] with n hn
  intro v hv u hu
  exact hi (a := (u,v,n)) ⟨subset_of_mem_nhdsSet hU hu,hi' (a := (v,n)) ⟨hrW hv,hn⟩⟩

/-- Every compactified derivative cluster with a finite scalar offset satisfies
the enclosing-loop upper bound along any cofinal sequence of initial degrees. -/
theorem derivative_cluster_le_barrier {P : ℕ → ℂ[X]} {d k : ℕ → ℕ} {μ : FiniteMeasure ℂ}
    {σ : FiniteMeasure PoleSphere} {w : ℂ} {c t : ℝ}
    (hp : ∀ n, P n ≠ 0) (hdeg : ∀ n, (P n).natDegree ≤ d n) (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun i => (k i : ℝ)/d i) atTop (𝓝 t))
    (hin : Tendsto (fun i => zeroMeasure (d i) (P i)) atTop (𝓝 μ))
    (hq : ∀ n, macDerivative (k n) (P n) ≠ 0)
    (hσ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (macDerivative (k n) (P n)))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (macDerivative (k n) (P n))) atTop (𝓝 c)) :
    canonicalPotential (finitePoles σ) w+(c:EReal) ≤ derivativeBarrier μ w t := by
  apply le_iInf
  intro γ
  by_contra! h
  obtain ⟨s,hgs,hsv⟩ := EReal.exists_between_coe_real h
  obtain ⟨a,hga,has⟩ := EReal.exists_between_coe_real hgs
  have hi (x : ℂ) (b : ℝ) (hb : canonicalPotential μ x < (b:EReal)) :
      LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (P n).eval z) x b := by
    have hoff : Tendsto (fun n => logOffset (d n) (P n) (P n)) atTop (𝓝 0) := by simp [logOffset]
    apply rate_from_disk_limits (c := 0) hp hd (by simpa using hb)
    exact fun r hr => diskModulus_tendsto_weak hp hp hdeg hin hoff x hr
  obtain ⟨r,hr,hub⟩ := weighted_loop_bound γ hp hd ht hi (fun u => (le_iSup _ u).trans_lt hga)
  have hn (u : ℝ) : ‖γ.path u‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using γ.avoids u)
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image (((γ.smooth.continuous_deriv (by simp)).norm.div
    γ.smooth.continuous.norm hn).continuousOn : ContinuousOn _ (Icc (0:ℝ) 1))
  have htop := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).atTop_mul_const
    (sub_pos.mpr (EReal.coe_lt_coe_iff.mp has))
  apply hsv.not_ge
  apply canonical_le_exponential_rate hp hq hd (fun n => by rw [macDerivative_natDegree]; exact (Nat.sub_le ..).trans (hdeg n)) hσ hc
  refine ⟨r,hr,?_⟩
  filter_upwards [hub,htop.eventually_ge_atTop (K/(2*π))] with n hu hk
  intro v hv
  have hM := radialMahler_pos (hp n) zero_lt_one
  have hco := γ.derivative_bound (P n) v (k n) (mul_nonneg hM.le (exp_nonneg _)) (hu v hv)
    (fun u hu => (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hn u)))).mp (hK (mem_image_of_mem _ hu)))
  change K/(2*π) ≤ (d n:ℝ)*(s-a) at hk
  have hK' : K/(2*π) ≤ exp ((d n:ℝ)*(s-a)) := hk.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  calc _ ≤ _ := hco
       _ = (radialMahler (P n) 1*exp (d n*a))*(K/(2*π)) := by ring
       _ ≤ (radialMahler (P n) 1*exp (d n*a))*exp (d n*(s-a)) :=
          mul_le_mul_of_nonneg_left hK' (mul_nonneg hM.le (exp_nonneg _))
       _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

end ZeroEvolution
