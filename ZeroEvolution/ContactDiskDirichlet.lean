/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPerron
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl

noncomputable section
open Filter Set Metric Real MeasureTheory InnerProductSpace AddCircle
open scoped Topology BoundedContinuousFunction ComplexConjugate

namespace ZeroEvolution

private abbrev period := 2*π

private theorem fourier_nat (n : ℕ) (x : AddCircle period) :
    fourier (n : ℤ) x = (fourier 1 x)^n := by
  induction n with
  | zero => simp [fourier_zero]
  | succ n ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]

/-- Harmonic polynomials approximate arbitrary continuous real boundary data
uniformly on a disk circle. Positive Fourier modes extend as ordinary complex
powers and negative modes extend by conjugation. -/
theorem harmonic_approximation_on_sphere {f : ℂ → ℝ} (hf : Continuous f) (c : ℂ) {r : ℝ}
    (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℂ → ℝ, HarmonicOnNhd H univ ∧ ∀ z ∈ sphere c r, |H z-f z| < ε := by
  letI : Fact (0 < period) := ⟨two_pi_pos⟩
  let p (x : AddCircle period) := c+(r:ℂ)*fourier 1 x
  let g : C(AddCircle period,ℂ) := ⟨fun x => (f (p x):ℂ),Complex.continuous_ofReal.comp
    (hf.comp (continuous_const.add (continuous_const.mul (fourier 1).continuous)))⟩
  let S := Submodule.span ℂ (range (@fourier period))
  have hg : g ∈ closure (S : Set C(AddCircle period,ℂ)) := by
    change g ∈ (Submodule.span ℂ (range (@fourier period))).topologicalClosure
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨q,hq,hclose⟩ := Metric.mem_closure_iff.mp hg ε hε
  let Z (z : ℂ) := (z-c)/(r:ℂ)
  have hZ (x : AddCircle period) : Z (p x) = fourier 1 x := by
    dsimp [Z,p]
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]
  have hlift (v : C(AddCircle period,ℂ)) (hv : v ∈ S) :
      ∃ V : ℂ → ℂ, HarmonicOnNhd V univ ∧ ∀ x, V (p x) = v x := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,rfl⟩ := hv
      cases j with
      | ofNat n =>
        refine ⟨fun z => (Z z)^n,fun z _ => (show AnalyticAt ℂ (fun z => (Z z)^n) z by
          dsimp [Z]; fun_prop).harmonicAt,fun x => ?_⟩
        change (Z (p x))^n = fourier (n:ℤ) x
        rw [hZ,fourier_nat]
      | negSucc n =>
        let F (z : ℂ) := (Z z)^(n+1)
        have hF : HarmonicOnNhd F univ := fun z _ => (show AnalyticAt ℂ F z by dsimp [F,Z]; fun_prop).harmonicAt
        refine ⟨fun z => conj (F z),hF.comp_CLM Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap,
          fun x => ?_⟩
        change conj ((Z (p x))^(n+1)) = fourier (-((n+1:ℕ):ℤ)) x
        rw [hZ,fourier_neg,fourier_nat]
    | zero => exact ⟨fun _ => 0,harmonicOnNhd_const _,fun _ => rfl⟩
    | add v t _ _ hv ht =>
      obtain ⟨V,hV,hv⟩ := hv
      obtain ⟨T,hT,ht⟩ := ht
      exact ⟨V+T,hV.add hT,fun x => by simp [hv,ht]⟩
    | smul a v _ hv =>
      obtain ⟨V,hV,hv⟩ := hv
      exact ⟨a • V,hV.comp_CLM (a • ContinuousLinearMap.id ℝ ℂ),fun x => by simp [hv]⟩
  obtain ⟨H,hH,hq⟩ := hlift q hq
  refine ⟨fun z => (H z).re,hH.comp_CLM Complex.reCLM,?_⟩
  intro z hz
  have hz' : z ∈ range (circleMap c r) := by rw [range_circleMap,abs_of_pos hr]; exact hz
  obtain ⟨θ,rfl⟩ := hz'
  let x : AddCircle period := θ
  have hx : p x = circleMap c r θ := by
    change c+(r:ℂ)*fourier 1 (θ : AddCircle period) = _
    rw [fourier_coe_apply]
    unfold circleMap
    congr 2
    push_cast
    congr 1
    field_simp
  rw [← hx]
  change |(H (p x)).re-f (p x)| < ε
  rw [hq]
  have h := (ContinuousMap.dist_apply_le_dist (f := q) (g := g) x).trans_lt (show dist q g < ε by rwa [dist_comm])
  change |(q x).re - (f (p x):ℝ)| < ε
  exact (Complex.abs_re_le_norm (q x-g x)).trans_lt (by simpa [dist_eq_norm] using h)

private theorem harmonic_lower_ball {c z : ℂ} {r : ℝ} {H : ℂ → ℝ} (hH : HarmonicOnNhd H univ)
    (hB : ∀ x ∈ sphere c r, 0 ≤ H x) (hz : z ∈ ball c r) : 0 ≤ H z := by
  have hc : Continuous H := continuousOn_univ.mp hH.continuousOn
  obtain ⟨M,hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hc.continuousOn
  have hm : PerronMajorant (ball c r) 0 H := by
    have hlo (x : ℂ) (hx : x ∈ ball c r) : -M ≤ H x :=
      (abs_le.mp (by simpa [Real.norm_eq_abs] using hM x (ball_subset_closedBall hx))).1
    refine ⟨⟨-M,hlo⟩,hc.continuousOn.lowerSemicontinuousOn,?_,?_⟩
    · intro a s hs _
      exact ⟨hc.continuousOn.circleIntegrable hs.le,
        (HarmonicOnNhd.circleAverage_eq (hH.mono (subset_univ _))).le⟩
    · intro x hx d hd
      have hh : d < H x := (show d < 0 from hd).trans_le (hB x (frontier_ball_subset_sphere hx))
      exact (hc.continuousWithinAt.eventually (lt_mem_nhds hh)).mono fun _ h => h.le
  exact hm.nonneg isOpen_ball isBounded_ball (fun _ _ => le_rfl) hz

private theorem harmonic_abs_bound {c : ℂ} {r B : ℝ} {H : ℂ → ℝ}
    (hH : HarmonicOnNhd H univ) (hB : ∀ x ∈ sphere c r, |H x| ≤ B) :
    ∀ z ∈ closedBall c r, |H z| ≤ B := by
  intro z hz
  by_cases he : z ∈ ball c r
  · apply abs_le.mpr
    have h₁ := harmonic_lower_ball ((harmonicOnNhd_const B).add hH) (fun x hx => by
      change 0 ≤ B+H x; linarith [(abs_le.mp (hB x hx)).1]) he
    have h₂ := harmonic_lower_ball ((harmonicOnNhd_const B).sub hH) (fun x hx => by
      change 0 ≤ B-H x; linarith [(abs_le.mp (hB x hx)).2]) he
    change 0 ≤ B+H z at h₁
    change 0 ≤ B-H z at h₂
    constructor <;> linarith
  · exact hB z (le_antisymm hz (le_of_not_gt he))

/-- Every continuous datum admits a continuous harmonic replacement inside
a disk. The replacement agrees with the original datum everywhere outside
the open disk and satisfies the circle mean identity on each interior disk. -/
theorem exists_disk_replacement {f : ℂ → ℝ} (hf : Continuous f) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ u : ℂ → ℝ, Continuous u ∧ EqOn u f (ball c r)ᶜ ∧
      ∀ a s, 0 < s → closedBall a s ⊆ ball c r → circleAverage u a s = u a := by
  classical
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hl : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose H hH happrox using fun n => harmonic_approximation_on_sphere hf c hr (he n)
  have hcH (n : ℕ) : Continuous (H n) := continuousOn_univ.mp (hH n).continuousOn
  have hU : UniformCauchySeqOn H atTop (closedBall c r) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually_lt_const (half_pos hε))
    refine ⟨N,fun m hm n hn z hz => ?_⟩
    have hb (x : ℂ) (hx : x ∈ sphere c r) : |(H m-H n) x| ≤ e m+e n := by
      change |H m x-H n x| ≤ _
      calc _ ≤ |H m x-f x|+|f x-H n x| := abs_sub_le .. 
           _ ≤ _ := add_le_add (happrox m x hx).le (by rw [abs_sub_comm]; exact (happrox n x hx).le)
    rw [Real.dist_eq]
    exact (harmonic_abs_bound ((hH m).sub (hH n)) hb z hz).trans_lt (by linarith [hN m hm,hN n hn])
  have hlim (z : ℂ) (hz : z ∈ closedBall c r) : ∃ v : ℝ, Tendsto (fun n => H n z) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hU ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn z hz⟩
  let G (z : ℂ) := if hz : z ∈ closedBall c r then (hlim z hz).choose else f z
  have hG (x : ℂ) (hx : x ∈ closedBall c r) : Tendsto (fun n => H n x) atTop (𝓝 (G x)) := by
    simpa only [G,dif_pos hx] using (hlim x hx).choose_spec
  have hconv := hU.tendstoUniformlyOn_of_tendsto hG
  have hc := hconv.continuousOn (Frequently.of_forall fun n => (hcH n).continuousOn)
  have hboundary (z : ℂ) (hz : z ∈ sphere c r) : G z = f z := by
    apply tendsto_nhds_unique (hG _ (sphere_subset_closedBall hz))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hl.eventually_lt_const hε] with n hn
    exact (happrox n z hz).trans hn
  let u := (ball c r).piecewise G f
  have hu : Continuous u := continuous_piecewise (fun z hz => hboundary z (frontier_ball_subset_sphere hz))
    (by simpa [closure_ball c hr.ne'] using hc) hf.continuousOn
  have hgg (z : ℂ) (hz : z ∈ closedBall c r) : u z = G z := by
    by_cases hx : z ∈ ball c r
    · simp [u,hx]
    · simp [u,hx,hboundary z (le_antisymm hz (le_of_not_gt hx))]
  refine ⟨u,hu,fun z hz => by simp [u,show z ∉ ball c r from hz],?_⟩
  intro a s hs hB
  have hbc := hB.trans ball_subset_closedBall
  have hat : a ∈ closedBall c r := hbc (mem_closedBall_self hs.le)
  suffices hh : ∀ ε > 0, |circleAverage u a s-u a| ≤ ε by
    by_contra hne
    have he := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hh _ (half_pos he)]
  intro ε hε
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hconv (ε/2) (half_pos hε)).exists
  have hb (z : ℂ) (hz : z ∈ sphere a |s|) : |u z-H n z| ≤ ε/2 := by
    rw [abs_of_pos hs] at hz
    have hz' := hbc (sphere_subset_closedBall hz)
    rw [hgg z hz']
    exact (hn z hz').le
  have huI := hu.continuousOn.circleIntegrable (c := a) hs.le
  have hHI := (hcH n).continuousOn.circleIntegrable (c := a) hs.le
  have hmean := HarmonicOnNhd.circleAverage_eq ((hH n).mono (subset_univ (closedBall a |s|)))
  have hav := abs_circleAverage_le_circleAverage_abs (f := fun z => u z-H n z) (c := a) (R := s)
  have hhi := circleAverage_mono_on_of_le_circle ((huI.sub hHI).abs) hb
  rw [circleAverage_fun_sub huI hHI,hmean] at hav
  calc _ ≤ |circleAverage u a s-H n a|+|H n a-u a| := abs_sub_le ..
       _ ≤ ε/2+ε/2 := add_le_add (hav.trans hhi) (by rw [abs_sub_comm,hgg a hat]; exact (hn a hat).le)
       _ = _ := add_halves ε

end ZeroEvolution
