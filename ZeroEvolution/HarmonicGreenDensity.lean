/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HarmonicGreenMeans
import ZeroEvolution.DiskMeanBounds
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
open Set Filter Metric MeasureTheory Real
open scoped Topology ENNReal
namespace ZeroEvolution

private theorem green_zero_off {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∉ Ω → harmonicGreenPotential ω a z = 0 := by
  let K (n : ℕ) := closedBall (0:ℂ) n \ Ω
  have hm n : MeasurableSet (K n) := measurableSet_closedBall.diff ho.measurableSet
  have he (n : ℕ) : ∀ᵐ z ∂(volume:Measure ℂ), z ∈ K n → harmonicGreenPotential ω a z = 0 := by
    apply (ae_restrict_iff' (hm n)).mp
    filter_upwards [hω.green_ae_zero_on hb ha (hm n)
      (isBounded_closedBall.subset (fun _ hz => hz.1)) (fun _ hz => hz.2),
      ae_restrict_mem (μ := (volume:Measure ℂ)) (hm n)] with z hz hK
    have hza : z ≠ a := by rintro rfl; exact hK.2 ha
    rw [hω.green_eq hb ha hza,hz,sub_self]
  filter_upwards [ae_all_iff.mpr he] with z hz hn
  obtain ⟨n,hn'⟩ := exists_nat_ge ‖z‖
  exact hz n ⟨by simpa [mem_closedBall] using hn',hn⟩

private theorem integrableOn_disk_of_bound {F : ℂ → ℝ} (hf : Measurable F) {x : ℂ} {r B : ℝ}
    (hb : ∀ y ∈ closedBall x r, ‖F y‖ ≤ B) : IntegrableOn F (closedBall x r) := by
  haveI : IsFiniteMeasure ((volume:Measure ℂ).restrict (closedBall x r)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  exact (integrable_const B).mono' hf.aestronglyMeasurable ((ae_restrict_mem measurableSet_closedBall).mono hb)

/-- A point outside the domain at which the domain has zero area density
and the Green function vanishes cannot carry positive finite area density
of harmonic measure. -/
theorem IsHarmonicMeasure.no_positive_area_density {Ω : Set ℂ} {a x : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω)
    (hx : x ≠ a) (he : harmonicGreenPotential ω a x = 0) {D : ℝ} (hD : 0 < D)
    (hd : Tendsto (fun j => diskMass ω.toFiniteMeasure x j/(dyadicRadius j)^2) atTop (𝓝 D))
    (hΩ : Tendsto (fun j => (volume : Measure ℂ).real (Ω ∩ closedBall x (dyadicRadius j))/
      (dyadicRadius j)^2) atTop (𝓝 0)) : False := by
  obtain ⟨c,C,hc,hC,h⟩ := hω.green_dyadic_growth hb ha hx he hD hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let F := harmonicGreenPotential ω a
  have hF := measurable_harmonicGreenPotential ω a
  let ε := π*c/(1024*C)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨j,hj,hjx,hjΩ⟩ := ((eventually_ge_atTop N).and
    (((tendsto_nhdsWithin_iff.mp dyadicRadius_tendsto).1.eventually_lt_const (dist_pos.mpr hx)).and
      (hΩ.eventually_lt_const hε))).exists
  let R := dyadicRadius j
  have hR : 0 < R := dyadicRadius_pos j
  have hR1 : R ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hR' : dyadicRadius (j+1) = R/2 := dyadicRadius_succ _
  have hR'' : dyadicRadius (j+2) = R/4 := by rw [show j+2 = j+1+1 by omega,dyadicRadius_succ,hR']; ring
  obtain ⟨B,hB⟩ := hω.green_bounded_on hb ha hjx
  have hBi := integrableOn_disk_of_bound hF hB
  have hpos (y : ℂ) (hy : y ∈ closedBall x R) : 0 ≤ F y :=
    hω.green_nonneg hb ha (fun e => hjx.not_ge (by simpa [e,mem_closedBall,dist_comm] using hy))
  have inner : closedBall x (R/2) ⊆ closedBall x R := closedBall_subset_closedBall (by linarith)
  have hmpos (r : ℝ) (hr : 0 < r) (hr' : r ≤ R) : 0 ≤ circleAverage F x r :=
    (hpos x (mem_closedBall_self hR.le)).trans (hω.green_submean hb ha hr (hr'.trans hjx.le))
  have hmup (r : ℝ) (hr : 0 < r) (hr' : r ≤ R) : circleAverage F x r ≤ C*R^2 :=
    (green_circleMean_mono ω hr hr' hR1 hjx.le).trans (hN j hj).2
  have hup : (∫ y in closedBall x R, F y) ≤ π*R^2*(C*R^2) :=
    (disk_integral_between_means hF x hR le_rfl hR.le hB
      (fun r hr => hmpos r hr.1 hr.2) (fun r hr => hmup r hr.1 hr.2) (fun r hr => hmpos r hr.1 hr.2)).2
  have hloc (y : ℂ) (hy : y ∈ closedBall x (R/2)) : F y ≤ 4*C*R^2 := by
    have hsub : closedBall y (R/2) ⊆ closedBall x R := closedBall_subset_closedBall' (by
      have := mem_closedBall.mp hy; linarith)
    have hdist : R/2 ≤ dist y a := by
      have h := dist_triangle x y a
      rw [dist_comm x y] at h
      linarith [mem_closedBall.mp hy]
    have h₁ := disk_integral_submean hF y (half_pos hR) (fun z hz => hB z (hsub hz))
      (fun r hr => hω.green_submean hb ha hr.1 (hr.2.trans hdist))
    have h₂ := setIntegral_mono_set hBi ((ae_restrict_mem measurableSet_closedBall).mono hpos) hsub.eventuallyLE
    apply le_of_mul_le_mul_left (a := π*(R/2)^2) _ (by positivity)
    calc
      _ ≤ _ := h₁.trans (h₂.trans hup)
      _ = _ := by ring
  have hlow : π*((R/2)^2-(R/4)^2)*(c*(R/4)^2) ≤ ∫ y in closedBall x (R/2), F y := by
    apply (disk_integral_between_means hF x (half_pos hR) (by positivity : 0 ≤ R/4) (by linarith)
      (fun y hy => hB y (inner hy)) (fun r hr => hmpos r hr.1 (by linarith [hr.2]))
      (fun r hr => hmup r hr.1 (by linarith [hr.2])) ?_).1
    intro r hr
    rw [← hR'']
    apply (hN _ (by omega : N ≤ j+2)).1.trans
    apply green_circleMean_mono ω (dyadicRadius_pos _) (by rw [hR'']; exact hr.1.le)
      (by linarith [hr.2]) (by linarith [hr.2])
  have harea : volume.real (Ω ∩ closedBall x (R/2)) ≤ ε*R^2 :=
    (measureReal_mono (inter_subset_inter_right Ω inner)
      ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne).trans
      ((div_lt_iff₀ (sq_pos_of_pos hR)).mp hjΩ).le
  have hfinal : (∫ y in closedBall x (R/2), F y) ≤ volume.real (Ω ∩ closedBall x (R/2))*(4*C*R^2) := by
    haveI : IsFiniteMeasure ((volume:Measure ℂ).restrict (closedBall x (R/2))) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    calc
      _ ≤ ∫ y in closedBall x (R/2), Ω.indicator (fun _ => 4*C*R^2) y := by
        apply integral_mono_ae (hBi.mono_set inner) ((integrable_const _).indicator ho.measurableSet)
        filter_upwards [ae_restrict_mem measurableSet_closedBall,ae_restrict_of_ae (green_zero_off hω ho hb ha)] with y hy hext
        by_cases h : y ∈ Ω
        · rw [indicator_of_mem h]; exact hloc y hy
        · rw [indicator_of_notMem h,hext h]
      _ = _ := by rw [integral_indicator_const _ ho.measurableSet,measureReal_restrict_apply ho.measurableSet,smul_eq_mul]
  have hbound := hlow.trans (hfinal.trans (mul_le_mul_of_nonneg_right harea (by positivity)))
  have hev : ε*C = π*c/1024 := by dsimp [ε]; field_simp
  have hg : 0 < (π*c)*R^4 := by positivity
  nlinarith [congrArg (fun u : ℝ => 4*R^4*u) hev]

private theorem real_density_along_dyadic {ρ : ℝ≥0∞} (hρ : ρ ≠ ∞) (f : ℕ → ℝ≥0∞) (x : ℂ)
    (h : Tendsto (fun j => f j / volume (closedBall x (dyadicRadius j))) atTop (𝓝 ρ)) :
    Tendsto (fun j => (f j).toReal/(dyadicRadius j)^2) atTop (𝓝 (π*ρ.toReal)) := by
  have ht := ((ENNReal.tendsto_toReal hρ).comp h).const_mul π
  apply ht.congr'
  exact .of_forall fun j => by
    simp only [Function.comp_apply,ENNReal.toReal_div,Complex.volume_closedBall,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (dyadicRadius_pos j).le,ENNReal.coe_toReal]
    change π*((f j).toReal / ((dyadicRadius j)^2*π)) = _
    field_simp [Real.pi_ne_zero,(dyadicRadius_pos j).ne']

/-- Every ordinary harmonic measure of a bounded plane domain is singular
to two-dimensional Lebesgue measure. -/
theorem IsHarmonicMeasure.mutuallySingular_volume {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω) :
    (ω:Measure ℂ) ⟂ₘ volume := by
  let m := (ω:Measure ℂ)
  apply (Measure.rnDeriv_eq_zero m volume).mp
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv m volume,Measure.rnDeriv_ne_top m volume,
    Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume ho.measurableSet,
    green_zero_off hω ho hb ha] with x hx htop hden hzero
  change m.rnDeriv volume x = 0
  by_cases h : x ∈ Ω
  · obtain ⟨r,hr,hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds h)
    have he : ∀ᶠ j in atTop, m (closedBall x (dyadicRadius j)) = 0 := by
      filter_upwards [(tendsto_nhdsWithin_iff.mp dyadicRadius_tendsto).1.eventually_lt_const hr] with j hj
      apply measure_mono_null _ hω.supported
      exact (closedBall_subset_closedBall hj.le).trans (hrΩ.trans fun z hz hf =>
        (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hf hz))
    apply tendsto_nhds_unique (hx.comp dyadicRadius_tendsto)
    apply tendsto_const_nhds.congr'
    exact he.mono fun j hj => by simp [hj]
  · by_contra hn
    have hx' := hx.comp dyadicRadius_tendsto
    have hden' := hden.comp dyadicRadius_tendsto
    rw [indicator_of_notMem h] at hden'
    have hd := real_density_along_dyadic htop _ x hx'
    have hΩ := real_density_along_dyadic ENNReal.zero_ne_top _ x hden'
    simp only [ENNReal.toReal_zero,mul_zero] at hΩ
    have hxa : x ≠ a := by rintro rfl; exact h ha
    apply hω.no_positive_area_density ho hb ha hxa (hzero h)
      (mul_pos pi_pos (ENNReal.toReal_pos hn htop)) hd hΩ

theorem absolutelyContinuous_singularToHarmonicMeasure {μ : Measure ℂ} (hμ : μ ≪ volume) :
    SingularToHarmonicMeasure μ := by
  intro Ω ho _ hb a ha ω hω
  exact (hω.mutuallySingular_volume ho hb ha).symm.mono_ac hμ Measure.AbsolutelyContinuous.rfl

/-- An absolutely continuous measure plus countably many atoms is singular to boundary
harmonic measure, so it satisfies the hypothesis of Theorem 1 (§3). -/
theorem density_add_atomic_singularToHarmonicMeasure {ι : Type*} [Countable ι]
    (ρ : ℂ → ℝ≥0∞) (b : ι → ℂ) (c : ι → ℝ≥0∞) :
    SingularToHarmonicMeasure (volume.withDensity ρ + Measure.sum (fun i => c i • Measure.dirac (b i))) :=
  (absolutelyContinuous_singularToHarmonicMeasure (withDensity_absolutelyContinuous _ _)).add_atomic b c

end ZeroEvolution
