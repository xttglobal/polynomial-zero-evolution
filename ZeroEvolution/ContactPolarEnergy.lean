/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPolar

noncomputable section
open Filter Finset MeasureTheory Metric Set Real
open scoped Topology ENNReal
namespace ZeroEvolution

private def diskTest (r : ℝ) (p : ℂ × ℂ) : ℝ :=
  {q : ℂ × ℂ | dist q.1 q.2 ≤ r}.indicator (fun _ => 1) p

private theorem diskTest_measurable (r : ℝ) : Measurable (diskTest r) :=
  measurable_const.indicator (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)

private theorem diskTest_integral (μ : FiniteMeasure ℂ) (x : ℂ) (j : ℕ) :
    ∫ y, diskTest (dyadicRadius j) (x,y) ∂μ = diskMass μ x j := by
  have h : (fun y => diskTest (dyadicRadius j) (x,y)) =
      (closedBall x (dyadicRadius j)).indicator (fun _ => (1:ℝ)) := by
    funext y
    by_cases hy : dist y x ≤ dyadicRadius j <;> simp [diskTest, mem_closedBall, dist_comm x y, hy]
  rw [h]
  exact integral_indicator_one measurableSet_closedBall

theorem diskMass_measurable (μ : FiniteMeasure ℂ) (j : ℕ) : Measurable (fun x => diskMass μ x j) := by
  simp_rw [← diskTest_integral]
  exact (diskTest_measurable _).stronglyMeasurable.integral_prod_right'.measurable

private theorem diskMass_integrable (μ ν : FiniteMeasure ℂ) (j : ℕ) :
    Integrable (fun x => diskMass μ x j) (ν : Measure ℂ) := by
  apply (integrable_const (μ.mass:ℝ)).mono' (diskMass_measurable μ j).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ diskMass μ x j from ENNReal.toReal_nonneg)]
  exact measureReal_mono (subset_univ _)

theorem dyadicEnergy_measurable (μ : FiniteMeasure ℂ) (n : ℕ) : Measurable (fun x => dyadicEnergy μ x n) :=
  Finset.measurable_fun_sum _ (fun j _ => diskMass_measurable μ j)

theorem dyadicEnergy_integrable (μ ν : FiniteMeasure ℂ) (n : ℕ) :
    Integrable (fun x => dyadicEnergy μ x n) (ν : Measure ℂ) :=
  integrable_finsetSum _ fun j _ => diskMass_integrable μ ν j

theorem dyadicEnergy_symm (μ ν : FiniteMeasure ℂ) (n : ℕ) :
    ∫ x, dyadicEnergy μ x n ∂ν = ∫ y, dyadicEnergy ν y n ∂μ := by
  unfold dyadicEnergy
  rw [integral_finsetSum _ (fun j _ => diskMass_integrable μ ν j),
    integral_finsetSum _ (fun j _ => diskMass_integrable ν μ j)]
  apply sum_congr rfl
  intro j _
  simp_rw [← diskTest_integral]
  have hi : Integrable (diskTest (dyadicRadius j)) ((ν : Measure ℂ).prod (μ : Measure ℂ)) := by
    apply (integrable_const (1:ℝ)).mono' (diskTest_measurable _).aestronglyMeasurable
    apply ae_of_all
    rintro ⟨x,y⟩
    by_cases h : dist x y ≤ dyadicRadius j <;> simp [diskTest, h]
  rw [integral_integral_swap (f := fun x y => diskTest (dyadicRadius j) (x,y)) hi]
  congr 1
  funext y
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases h : dist x y ≤ dyadicRadius j <;> simp [diskTest, h, dist_comm y x]

/-- A measure with its dyadic potentials bounded on a carrier has those potentials
bounded on the whole plane. Choose a carrier point in the smallest nonempty ball
in the finite list, and enlarge all other balls by one dyadic step. -/
theorem dyadicEnergy_restrict_upper (μ : FiniteMeasure ℂ) {s : Set ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y ∈ s, ∀ n, dyadicEnergy μ y n ≤ C)
    (w : ℂ) (n : ℕ) : dyadicEnergy (μ.restrict s) w n ≤ (μ.mass : ℝ) + C := by
  let ν := μ.restrict s
  change dyadicEnergy ν w n ≤ _
  induction n with
  | zero => simpa [dyadicEnergy] using add_nonneg (NNReal.coe_nonneg μ.mass) hC
  | succ n ih =>
    by_cases h : (ν : Measure ℂ) (closedBall w (dyadicRadius n)) = 0
    · have hz : diskMass ν w n = 0 := by simp [diskMass, Measure.real, h]
      simpa only [dyadicEnergy, sum_range_succ, hz, add_zero] using ih
    · have hne : ((closedBall w (dyadicRadius n)) ∩ s).Nonempty := by
        apply nonempty_of_measure_ne_zero (μ := (μ : Measure ℂ))
        simpa [ν, FiniteMeasure.restrict_measure_eq, Measure.restrict_apply measurableSet_closedBall] using h
      obtain ⟨y,hy,hy'⟩ := hne
      have hbd (j : ℕ) (hj : j < n) : diskMass ν w (j+1) ≤ diskMass μ y j := by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        apply (Measure.restrict_apply_le _ _).trans
        apply measure_mono (closedBall_subset_closedBall' ?_)
        have hdis : dist w y ≤ dyadicRadius n := by simpa [dist_comm w y] using hy
        have hd := dyadicRadius_antitone (show j+1 ≤ n by omega)
        have he : dyadicRadius (j+1) = dyadicRadius j / 2 := by simp [dyadicRadius, pow_succ, div_eq_mul_inv]
        linarith
      have h0 : diskMass ν w 0 ≤ μ.mass := by
        exact ENNReal.toReal_mono (measure_ne_top _ _) ((Measure.restrict_apply_le _ _).trans (measure_mono (subset_univ _)))
      rw [dyadicEnergy, sum_range_succ']
      apply le_trans (add_le_add (sum_le_sum fun j hj => hbd j (mem_range.mp hj)) h0)
      rw [add_comm (μ.mass : ℝ) C]
      exact add_le_add_left (hb y hy' n) _

private theorem energy_tendsto_top {σ : FiniteMeasure ℂ} {x : ℂ} (h : canonicalPotential σ x = ⊥) :
    Tendsto (dyadicEnergy σ x) atTop atTop := by
  have hm : Monotone (dyadicEnergy σ x) := monotone_nat_of_le_succ fun n => by
    simp only [dyadicEnergy, sum_range_succ]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  rw [tendsto_atTop_atTop]
  intro b
  have hu : ¬∃ C : ℝ, ∀ j, dyadicEnergy σ x j ≤ C := by
    intro h'
    exact (canonicalPotential_ne_bot_iff_energy_bounded σ x).mpr h' h
  push Not at hu
  obtain ⟨j,hj⟩ := hu b
  exact ⟨j, fun n hn => hj.le.trans (hm hn)⟩

private theorem bounded_energy_carrier_null (μ σ : FiniteMeasure ℂ) {s : Set ℂ}
    (hs : MeasurableSet s) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y ∈ s, ∀ n, dyadicEnergy μ y n ≤ C)
    (hp : ∀ x ∈ s, canonicalPotential σ x = ⊥) : (μ : Measure ℂ) s = 0 := by
  let ν := μ.restrict s
  let B := ((μ.mass : ℝ) + C) * σ.mass
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hub (n : ℕ) : (∫ x, dyadicEnergy σ x n ∂ν) ≤ B := by
    rw [dyadicEnergy_symm]
    calc _ ≤ ∫ _, (μ.mass:ℝ) + C ∂(σ : Measure ℂ) :=
           integral_mono (dyadicEnergy_integrable ν σ n) (integrable_const _)
             (fun w => dyadicEnergy_restrict_upper μ hC hb w n)
         _ = _ := by rw [integral_const, smul_eq_mul]; exact mul_comm ..
  by_contra h0
  have hmass : 0 < (ν.mass : ℝ) := by
    change 0 < ((μ : Measure ℂ).restrict s).real univ
    rw [measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos h0 (measure_ne_top _ _)
  let K := (B+1)/(ν.mass:ℝ)
  have hK : 0 < K := div_pos (by linarith) hmass
  have hmem : ∀ᵐ x ∂(ν : Measure ℂ), x ∈ s := ae_restrict_mem hs
  have hlim : Tendsto (fun n => ∫ x, min K (dyadicEnergy σ x n) ∂ν) atTop (𝓝 (∫ _, K ∂(ν : Measure ℂ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => (measurable_const.min (dyadicEnergy_measurable σ n)).aestronglyMeasurable)
      (integrable_const _)
    · intro n
      apply ae_of_all
      intro x
      have hn : 0 ≤ dyadicEnergy σ x n := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hK.le hn)]
      exact min_le_left ..
    · filter_upwards [hmem] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [(energy_tendsto_top (hp x hx)).eventually_ge_atTop K] with n hn
      rw [min_eq_left hn]
  have hcontra : (∫ _, K ∂(ν : Measure ℂ)) ≤ B := by
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    apply le_trans ?_ (hub n)
    have hi : Integrable (fun x => min K (dyadicEnergy σ x n)) (ν : Measure ℂ) := by
      apply (integrable_const K).mono'
        (measurable_const.min (dyadicEnergy_measurable σ n)).aestronglyMeasurable
      apply ae_of_all
      intro x
      have hn : 0 ≤ dyadicEnergy σ x n := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hK.le hn)]
      exact min_le_left ..
    exact integral_mono hi (dyadicEnergy_integrable σ ν n) (fun x => min_le_right ..)
  rw [integral_const, smul_eq_mul, FiniteMeasure.measureReal_eq_coe_coeFn] at hcontra
  change (ν.mass:ℝ)*((B+1)/(ν.mass:ℝ)) ≤ B at hcontra
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hmass.ne'] at hcontra
  linarith

/-- On the pole set of any logarithmic potential, almost every point for another
measure is also a pole for that measure's own potential. -/
theorem ae_infinite_self_potential_on_pole_set (μ σ : FiniteMeasure ℂ) :
    ∀ᵐ x ∂(μ : Measure ℂ), canonicalPotential σ x = ⊥ → canonicalPotential μ x = ⊥ := by
  let S (n : ℕ) := {x | canonicalPotential σ x = ⊥} ∩ {x | ∀ j, dyadicEnergy μ x j ≤ n}
  have hnull (n : ℕ) : (μ : Measure ℂ) (S n) = 0 := by
    apply bounded_energy_carrier_null μ σ (C := (n:ℝ)) _ (by positivity)
      (fun _ h => h.2) (fun _ h => h.1)
    change MeasurableSet ({x | canonicalPotential σ x = ⊥} ∩ {x | ∀ j, dyadicEnergy μ x j ≤ (n:ℝ)})
    rw [Set.setOf_forall]
    exact ((canonicalPotential_upperSemicontinuous σ).measurable (measurableSet_singleton ⊥)).inter
      (MeasurableSet.iInter (fun j => measurableSet_le (dyadicEnergy_measurable μ j) measurable_const))
  have ha : ∀ᵐ x ∂(μ : Measure ℂ), ∀ n, x ∉ S n :=
    ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (hnull n)
  filter_upwards [ha] with x hx hp
  by_contra h
  obtain ⟨C,hb⟩ := (canonicalPotential_ne_bot_iff_energy_bounded μ x).mp h
  obtain ⟨n,hn⟩ := exists_nat_ge C
  exact hx n ⟨hp, fun j => (hb j).trans hn⟩

end ZeroEvolution
