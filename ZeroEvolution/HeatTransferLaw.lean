/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferIdentification
import ZeroEvolution.HeatTransferBarrierNormalization
import ZeroEvolution.HeatTransferDerivativeRate
import ZeroEvolution.HeatTransferAugmentedSchedule
import ZeroEvolution.HeatTransferRotation
import ZeroEvolution.HeatTransferDerivativeCriterion

noncomputable section
open Filter Set MeasureTheory Polynomial Real Metric InnerProductSpace
open scoped Topology NNReal Laplacian
namespace ZeroEvolution

private theorem distantBarrier_le_rate (H : DerivativeBarrierLowerAtNonatoms) {P : ℕ → ℂ[X]}
    {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    {d : ℕ → ℕ} (hd : StrictMono d) (w : ℂ) (hw : ∀ᵐ a ∂(μ : Measure ℂ), w.im ≠ a.im)
    {h D a : ℝ} (hh : 0 < h) (hD : 0 < D) (hlarge : 1 ≤ D^2/(2*h))
    (hr : LocalExponentialRate d (fun i => radialMahler (P (d i)) 1)
      (fun i => distantSequence h D w P (d i)) w a) : distantBarrier μ w h D ≤ (a:EReal) := by
  let q : ℝ≥0 := ⟨D^2/(2*h),by positivity⟩
  let A : ℂ := w+D
  let x : ℂ := w+D/2
  let s := 1+2*(q:ℝ)
  let t := (q:ℝ)/s
  let m (n : ℕ) := ⌊(q:ℝ)*n⌋₊
  let k (N : ℕ) := ⌊t*N⌋₊
  let j (n : ℕ) := n+2*m n
  let Q := augmentedPreparation q A P
  let ν := (1+2*q)⁻¹ • (μ+(2*q) • point A)
  let B := 2*(q:ℝ)*Real.log (max 1 ‖A‖)-q*Real.log 4-q*Real.log ‖x-A‖
  have hs' : 0 < s := by dsimp [s];positivity
  have q₁ : (1:ℝ≥0) ≤ q := by exact_mod_cast hlarge
  have t₀ : 0 < t := div_pos (by exact_mod_cast (zero_lt_one.trans_le q₁)) hs'
  have t₁ : t < 1 := (div_lt_one hs').mpr (by dsimp [s];linarith [q.coe_nonneg])
  have hk (n : ℕ) : k n ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) t₁.le)
  have ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop t₀.le).comp tendsto_natCast_atTop_atTop
  have hj : StrictMono j := by
    intro n N hN
    have hmn : m n ≤ m N := Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast hN.le) q.coe_nonneg)
    dsimp [j];omega
  have hQ : Prepares Q ν := augmentedPreparation_prepares hp q A
  have hsing := augmented_singularToHarmonicMeasure hs A q
  have hnA : A ≠ x := by
    intro H
    have e : (D:ℂ)=(D:ℂ)/2 := add_left_cancel H
    have he := congrArg Complex.re e
    simp at he;linarith
  have hnx : ∀ᵐ z ∂(ν : Measure ℂ), z ≠ x := by
    dsimp only [ν]
    rw [FiniteMeasure.toMeasure_smul]
    apply Measure.ae_smul_measure
    rw [FiniteMeasure.toMeasure_add,ae_add_measure_iff,FiniteMeasure.toMeasure_smul]
    exact ⟨hw.mono (fun z hz he => by subst z;apply hz;simp [x]),Measure.ae_smul_measure (by simpa [point] using hnA) _⟩
  have bound {b : ℝ} (hb : a < s*b+B) : derivativeBarrier ν x t ≤ (b:EReal) := by
    have hraw := distant_rate_to_augmented_derivative (fun n => (hp.1 n).1) hd.tendsto_atTop w hh hD hr (b := b)
      (by change a+(q:ℝ)*Real.log 4+q*Real.log ‖x-A‖ < 2*(q:ℝ)*Real.log (max 1 ‖A‖)+s*b
          dsimp only [B] at hb
          linarith)
    apply derivative_barrier_le_local_rate H hQ hsing k hk t₀ t₁ ht x hnx (hj.comp hd)
    have eQ (n : ℕ) : Q (j n) = augmented A (m n) (P n) := augmentedPreparation_schedule q₁ A P n
    have ek (n : ℕ) : k (j n) = m n := derivativeOrder_schedule n
    simp only [Function.comp_apply,eQ,ek]
    have hqval : (q:ℝ)=D^2/(2*h) := rfl
    simp only [Function.comp_def,j,m,A,x,hqval]
    exact hraw
  by_contra! ha
  obtain ⟨L,haL,hLD⟩ := EReal.exists_between_coe_real ha
  obtain ⟨l,hal,hlL⟩ := exists_between (EReal.coe_lt_coe_iff.mp haL)
  have hb := bound (b := (l-B)/s) (by rwa [← mul_div_assoc,mul_div_cancel_left₀ _ hs'.ne',sub_add_cancel])
  have hb' : derivativeBarrier ν x t < (((L-B)/s:ℝ):EReal) :=
    hb.trans_lt (EReal.coe_lt_coe_iff.mpr (div_lt_div_of_pos_right (sub_lt_sub_right hlL B) hs'))
  have hcap := distantBarrier_le_augmented_level μ w hh hD (q := q) rfl hb'
  change distantBarrier μ w h D ≤ ((s*((L-B)/s)+B:ℝ):EReal) at hcap
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ hs'.ne',sub_add_cancel] at hcap
  exact hLD.not_ge hcap

private theorem Prepares.heat_profile_cluster (H : DerivativeBarrierLowerAtNonatoms) {P : ℕ → ℂ[X]}
    {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    {h : ℝ} (hh : 0 < h) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) {η : FiniteMeasure ℂ} {c : ℝ}
    (hη : Tendsto (fun i => zeroMeasure (d i) (heat (d i) (-h) (P (d i)))) atTop (𝓝 η))
    (hc : Tendsto (fun i => logOffset (d i) (P (d i)) (heat (d i) (-h) (P (d i)))) atTop (𝓝 c)) :
    ∀ᵐ w : ℂ, canonicalPotential η w+c = heatBarrier μ w h := by
  have hm : μ.mass=1 := hp.mass_eq_one
  have hμ := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).tendsto_ae.eventually
    (good_horizontal_ordinates μ)
  have hgood := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.tendsto_ae.eventually hμ
  obtain ⟨f,hf,hdf⟩ := strictMono_subseq_of_tendsto_atTop hd
  let e := d ∘ f
  have he : StrictMono e := hdf
  have hν := hη.comp hf.tendsto_atTop
  have hsc := hc.comp hf.tendsto_atTop
  filter_upwards [hgood,heatBarrier_le_liminf_distantBarrier μ hm hh] with w hw hW
  apply le_antisymm (hp.heat_profile_upper hh hd hη hc w)
  by_contra! hn
  obtain ⟨s,hVs,hsW⟩ := EReal.exists_between_coe_real hn
  obtain ⟨a,hVa,has⟩ := EReal.exists_between_coe_real hVs
  obtain ⟨r,hr,hR⟩ := rate_from_disk_limits (P := P ∘ e) (Q := fun i => heat (e i) (-h) (P (e i)))
    (fun i => (hp.1 _).1) he.tendsto_atTop hVa (fun _ hr => diskModulus_tendsto_weak
      (fun i => (hp.1 _).1) (fun i => heat_ne_zero _ (hp.1 _).1 _) (fun i => by rw [heat_natDegree_preserved,(hp.1 _).2])
      hν hsc w hr)
  have haux := localExponentialRate_distant he.tendsto_atTop (fun n => (hp.1 n).2)
    (fun i => (radialMahler_pos (hp.1 (e i)).1 zero_lt_one).le) hh (sub_pos.mpr (EReal.coe_lt_coe_iff.mp has))
    (show LocalExponentialRate e _ _ w a from ⟨r,hr,hR⟩)
  have hb : ∀ᶠ D : ℝ in atTop, distantBarrier μ w h D ≤ (s:EReal) := by
    filter_upwards [haux,eventually_ge_atTop (2*h+1)] with D hD hlarge
    have Dpos : 0<D := by linarith
    simpa only [add_sub_cancel] using distantBarrier_le_rate H hp hs he w hw.2 hh Dpos
      (by rw [le_div_iff₀ (by positivity)];nlinarith [sq_nonneg (D-1)]) hD
  exact hsW.not_ge (hW.trans (liminf_le_of_frequently_le' hb.frequently))

/-- The deterministic negative real heat law and its canonical potential
profile, using the lower half of the nonatom differentiation theorem. -/
theorem Prepares.heat_law_of_derivative_barrier (H : DerivativeBarrierLowerAtNonatoms) {P : ℕ → ℂ[X]}
    {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    {h : ℝ} (hh : 0 < h) : ∃ (η : FiniteMeasure ℂ) (c : ℝ), η.mass=1 ∧
      Tendsto (fun n => zeroMeasure n (heat n (-h) (P n))) atTop (𝓝 η) ∧
      ∀ᵐ w : ℂ, canonicalPotential η w+c = heatBarrier μ w h :=
  hp.heat_law_from_cluster_profiles (-h) (fun w => heatBarrier μ w h)
    (fun _ hd _ _ hη hc => hp.heat_profile_cluster H hs hh hd hη hc)

/-- The input-normalized logarithms converge to the contour potential on
every compact disk, including for preparations with escaping roots. -/
theorem Prepares.heat_potential_L1_of_derivative_barrier (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    {h : ℝ} (hh : 0 < h) : ∀ R ≥ 0, Tendsto (fun n => ∫ z in closedBall (0:ℂ) R,
      |inputNormalizedLog n (P n) (heat n (-h) (P n)) z - (heatBarrier μ z h).toReal|) atTop (𝓝 0) := by
  obtain ⟨η,c,_,hw,he⟩ := hp.heat_law_of_derivative_barrier H hs hh
  apply hp.heat_log_from_cluster_profiles (-h) (fun z => heatBarrier μ z h) hw he
  exact fun d hd _ hc => hp.heat_profile_cluster H hs hh hd (hw.comp hd) hc

/-- Two preparations of the same input law have the same full heat limit. -/
theorem common_heat_law_of_derivative_barrier (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    {h : ℝ} (hh : 0 < h) : ∃ η : FiniteMeasure ℂ, η.mass=1 ∧
      ∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n (-h) (Q n))) atTop (𝓝 η) := by
  obtain ⟨η,a,hm,_,he⟩ := hp.heat_law_of_derivative_barrier H hs hh
  refine ⟨η,hm,fun Q hQ => ?_⟩
  obtain ⟨ν,b,_,hw,hf⟩ := hQ.heat_law_of_derivative_barrier H hs hh
  have hνη : ν = η := by
    apply finiteMeasure_eq_of_normalizedPotential_ae_eq_add ν η (a-b)
    filter_upwards [he,hf,canonicalPotential_ae η,canonicalPotential_ae ν] with w h₁ h₂ h₃ h₄
    have eq := h₁.trans h₂.symm
    rw [h₃,h₄,← EReal.coe_add,← EReal.coe_add,EReal.coe_eq_coe_iff] at eq
    linarith
  exact hνη ▸ hw

/-- At negative real time the output is the distributional Laplacian of the
heat barrier divided by 2π, tested against compactly supported C² functions.
The real representative can take any values on the null exceptional set. -/
theorem Prepares.heat_riesz_law_of_derivative_barrier (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hμ : SingularToHarmonicMeasure (μ : Measure ℂ))
    {h : ℝ} (hh : 0 < h) : ∃ η : FiniteMeasure ℂ, η.mass=1 ∧
      Tendsto (fun n => zeroMeasure n (heat n (-h) (P n))) atTop (𝓝 η) ∧
      ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ z : ℂ, (heatBarrier μ z h).toReal*(Δ ψ) z) = 2*Real.pi*∫ z, ψ z ∂(η:Measure ℂ) := by
  obtain ⟨η,c,hm,hw,he⟩ := hp.heat_law_of_derivative_barrier H hμ hh
  refine ⟨η,hm,hw,fun ψ hψ hs => ?_⟩
  have hi := integrable_potential_test η (continuous_test_laplacian hψ) (compactSupport_test_laplacian hψ hs)
  have hc := (continuous_test_laplacian hψ).integrable_of_hasCompactSupport (μ := volume)
    (compactSupport_test_laplacian hψ hs)
  rw [← normalizedPotential_riesz_identity η hψ hs]
  calc
    _ = ∫ z : ℂ, normalizedPotential η z*(Δ ψ) z+c*(Δ ψ) z := by
      apply integral_congr_ae
      filter_upwards [he,canonicalPotential_ae η] with z hz hz'
      rw [← hz,hz',← EReal.coe_add,EReal.toReal_coe,add_mul]
    _ = _ := by rw [integral_add hi (hc.const_mul c),integral_const_mul,
      integral_test_laplacian_eq_zero hψ hs,mul_zero,add_zero]

/-- At each prescribed rotation, compute the output charge from the
negative-real contour barrier in the rotated coordinates. -/
theorem heat_riesz_law_at_rotation_of_derivative_barrier (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    {c : ℂ} (hc₁ : ‖c‖=1) {r : ℝ} (hr : 0 < r) : ∃ η : FiniteMeasure ℂ, η.mass=1 ∧
      (∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ z : ℂ, (heatBarrier (μ.map (c⁻¹*·)) z r).toReal*(Δ ψ) z) =
          2*Real.pi*∫ z, ψ z ∂(η:Measure ℂ)) ∧
      ∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n (c^2*(-(r:ℂ))) (Q n))) atTop (𝓝 (η.map (c*·))) := by
  have hc : c ≠ 0 := fun he => by simp [he] at hc₁
  have h := singularToHarmonicMeasure_rotate hs (c := c⁻¹) (by simp [hc₁])
  have hp' := hp.scale (inv_ne_zero hc)
  obtain ⟨η,hm,hw⟩ := common_heat_law_of_derivative_barrier H hp' h hr
  obtain ⟨η',_,hweak,hR⟩ := hp'.heat_riesz_law_of_derivative_barrier H h hr
  have hη : η' = η := tendsto_nhds_unique hweak (hw _ hp')
  rw [hη] at hR
  refine ⟨η,hm,hR,fun Q hQ => ?_⟩
  have hlim := heat_limit_scale hc (hw _ (hQ.scale (inv_ne_zero hc)))
  have he (F : ℂ[X]) : scaleInput c (scaleInput c⁻¹ F) = F := by
    simpa only [inv_inv] using scaleInput_inv (inv_ne_zero hc) F
  simpa only [he] using hlim

/-- For nonzero complex time, the rotated contour formula identifies the
same output for every preparation of a planar probability measure. -/
theorem rotated_heat_riesz_law_of_derivative_barrier (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    {τ : ℂ} (hτ : τ ≠ 0) : ∃ (c : ℂ) (η : FiniteMeasure ℂ), ‖c‖=1 ∧ c^2*(-(‖τ‖:ℂ))=τ ∧ η.mass=1 ∧
      (∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ z : ℂ, (heatBarrier (μ.map (c⁻¹*·)) z ‖τ‖).toReal*(Δ ψ) z) =
          2*Real.pi*∫ z, ψ z ∂(η:Measure ℂ)) ∧
      ∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n τ (Q n))) atTop (𝓝 (η.map (c*·))) := by
  obtain ⟨c,_,hc,hrot⟩ := time_scale_factor hτ (R := 1) zero_lt_one
  simp only [one_pow,div_one] at hrot
  obtain ⟨η,hm,hR,hw⟩ := heat_riesz_law_at_rotation_of_derivative_barrier H hp hs hc (norm_pos_iff.mpr hτ)
  exact ⟨c,η,hc,hrot,hm,hR,hrot ▸ hw⟩

/-- The full deterministic heat conclusion at arbitrary complex time,
uniform over all preparations of the input probability measure. -/
theorem deterministic_heat_law_of_derivative_barrier (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    (τ : ℂ) : ∃ η : FiniteMeasure ℂ, η.mass=1 ∧
      ∀ Q : ℕ → ℂ[X], Prepares Q μ → Tendsto (fun n => zeroMeasure n (heat n τ (Q n))) atTop (𝓝 η) := by
  by_cases hτ : τ=0
  · subst τ
    exact ⟨μ,hp.mass_eq_one,fun Q hQ => by simpa using hQ.2⟩
  obtain ⟨c,η,_,_,hm,_,hw⟩ := rotated_heat_riesz_law_of_derivative_barrier H hp hs hτ
  refine ⟨η.map (c*·),?_,hw⟩
  exact (η.map_apply (show Measurable (c*·) by fun_prop) MeasurableSet.univ).trans hm

end ZeroEvolution
