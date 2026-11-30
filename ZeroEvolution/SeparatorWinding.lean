/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferLoop
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CoveringMap

noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace ZeroEvolution

/-- A logarithmic lift records one positive turn about the specified pole. -/
def PositiveLogLift (γ : ℝ → ℂ) (p : ℂ) : Prop := ∃ f : ℝ → ℂ, Continuous f ∧
  (∀ t, Complex.exp (f t) = γ t-p) ∧ ∀ t, f (t+1)-f t = (2*Real.pi:ℂ)*I

private theorem global_log {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace X] {g : X → ℂ} (hg : Continuous g) (hn : ∀ x, g x ≠ 0) (a : X) :
    ∃ f : X → ℂ, Continuous f ∧ ∀ x, Complex.exp (f x) = g x := by
  obtain ⟨f,⟨_,he⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g,hg⟩ : C(X,ℂ)) (Complex.exp_log (hn a)) hn
  exact ⟨f,f.continuous,fun x => congr($he x)⟩

private theorem exp_one_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℂ}
    (hf : Continuous f) (he : ∀ t, Complex.exp (f t) = 1) (a b : X) : f a = f b :=
  Complex.isCoveringMap_exp.const_of_comp hf (fun x y => Subtype.ext ((he x).trans (he y).symm)) a b

/-- Winding is constant when the pole travels along any continuous path
disjoint from the trace. A logarithm on the two real parameters gives this
without any Jordan separation theorem. -/
theorem PositiveLogLift.move {γ p : ℝ → ℂ} (hγ : Continuous γ) (hp : Continuous p)
    (hper : Function.Periodic γ 1) (hn : ∀ s t, γ t ≠ p s) (h : PositiveLogLift γ (p 0)) :
    PositiveLogLift γ (p 1) := by
  obtain ⟨g,hg,he⟩ := global_log ((hγ.comp continuous_snd).sub (hp.comp continuous_fst))
    (fun (x : ℝ × ℝ) => sub_ne_zero.mpr (hn x.1 x.2)) (0,0)
  let D (x : ℝ × ℝ) := g (x.1,x.2+1)-g x
  have hd : Continuous D := (hg.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hg
  have hD (x : ℝ × ℝ) : Complex.exp (D x) = 1 := by simp only [D,Complex.exp_sub,he,Pi.sub_apply,Function.comp_apply,hper x.2,div_self (sub_ne_zero.mpr (hn x.1 x.2))]
  obtain ⟨f,hf,hfe,hf1⟩ := h
  let d (t : ℝ) := g (0,t)-f t
  have hd' : Continuous d := (hg.comp (continuous_const.prodMk continuous_id)).sub hf
  have hd1 (t : ℝ) : Complex.exp (d t) = 1 := by simp only [d,Complex.exp_sub,he,Pi.sub_apply,Function.comp_apply,hfe,div_self (sub_ne_zero.mpr (hn 0 t))]
  have e := exp_one_const hd' hd1 1 0
  have e' : D (0,0) = (2*Real.pi:ℂ)*I := by
    dsimp [d] at e
    dsimp [D]
    have h := hf1 0
    simp only [zero_add] at h ⊢
    linear_combination e + h
  exact ⟨fun t => g (1,t),hg.comp (continuous_const.prodMk continuous_id),fun t => he (1,t),
    fun t => (exp_one_const hd hD (1,t) (0,0)).trans e'⟩

/-- A downward crossing of the negative ray at the seam and absence of
other crossings give a positive turn about the origin. -/
theorem positiveLogLift_of_single_crossing (γ : ℝ → ℂ) (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hn : ∀ t, γ t ≠ 0) (h₀ : (γ 0).re < 0) (h₀' : (γ 0).im = 0)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, γ t ∈ slitPlane)
    (hr : ∀ᶠ t in 𝓝[>] (0:ℝ), (γ t).im < 0) (hl : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 ≤ (γ t).im) :
    PositiveLogLift γ 0 := by
  obtain ⟨g,hg,he⟩ := global_log hc hn 0
  let T := Ioo (0:ℝ) 1
  let a : T := ⟨1/2,by constructor <;> norm_num⟩
  let D (t : T) := g t-Complex.log (γ t)
  haveI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hcD : Continuous D := (hg.comp continuous_subtype_val).sub
    ((hc.comp continuous_subtype_val).clog (fun t => hs t t.property))
  have eD (t : T) : Complex.exp (D t) = 1 := by simp only [D,Complex.exp_sub,he,exp_log (hn _),div_self (hn _)]
  let c := (D a).im
  have heq {t : ℝ} (ht : t ∈ T) : (g t).im = (γ t).arg+c := by
    have h := congrArg Complex.im (exp_one_const hcD eD ⟨t,ht⟩ a)
    change (g t-Complex.log (γ t)).im=c at h
    simp only [sub_im,log_im] at h
    linarith
  have eg : γ 1 = γ 0 := by simpa using hp 0
  have har := (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero h₀ h₀').comp
    (tendsto_nhdsWithin_iff.mpr ⟨(hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),hr⟩)
  have hal := (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := γ 1) (by rwa [eg]) (by rwa [eg])).comp
    (tendsto_nhdsWithin_iff.mpr ⟨(hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),hl⟩)
  have h0 : (g 0).im = -Real.pi+c := tendsto_nhds_unique
    (((continuous_im.comp hg).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((har.add_const c).congr' ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).mono fun _ ht => (heq ht).symm))
  have h1 : (g 1).im = Real.pi+c := tendsto_nhds_unique
    (((continuous_im.comp hg).tendsto 1).mono_left nhdsWithin_le_nhds)
    ((hal.add_const c).congr' ((show ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).mono fun _ ht => (heq ht).symm))
  let d (t : ℝ) := g (t+1)-g t
  have hd : Continuous d := (hg.comp (continuous_id.add continuous_const)).sub hg
  have hd1 (t : ℝ) : Complex.exp (d t) = 1 := by simp only [d,Complex.exp_sub,he,hp t,div_self (hn _)]
  have e0 : d 0 = (2*Real.pi:ℂ)*I := by
    apply Complex.ext
    · have e := congrArg norm (hd1 0)
      simpa only [Complex.norm_exp,norm_one,Real.exp_eq_one_iff,Complex.mul_I_re,
        Complex.mul_im,Complex.im_ofNat,ofReal_im,mul_zero,zero_mul,zero_add,neg_zero] using e
    · simp only [d,zero_add,sub_im,h1,h0,Complex.mul_I_im,Complex.mul_re,Complex.re_ofNat,ofReal_re,Complex.im_ofNat,ofReal_im,mul_zero,sub_zero]
      ring
  exact ⟨g,hg,fun t => by simpa using he t,fun t => (exp_one_const hd hd1 t 0).trans e0⟩

theorem PositiveLogLift.enclosingLoop {γ : ℝ → ℂ} {p : ℂ} (h : PositiveLogLift γ p)
    (hc : ContDiff ℝ (⊤ : ℕ∞) γ) (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) :
    ∃ C : EnclosingLoop 0, ∀ t, C.path t = γ t-p := by
  obtain ⟨f,hf,he,hf1⟩ := h
  refine ⟨{ path := fun t => γ t-p
            smooth := hc.sub contDiff_const
            periodic := fun t => congrArg (· - p) (hp t)
            simple := fun x hx y hy hxy => hi hx hy (sub_left_inj.mp hxy)
            angle := fun t => (f t).im
            angle_cont := continuous_im.comp hf
            wind := fun t => by
              have H := congrArg Complex.im (hf1 t)
              simp only [Complex.sub_im,Complex.mul_I_im,Complex.mul_re,Complex.re_ofNat,ofReal_re,
                Complex.im_ofNat,ofReal_im,mul_zero,sub_zero] at H
              linarith
            avoids := fun t => by rw [← he]; simpa using Complex.exp_ne_zero (f t)
            re_eq := fun t => by simp [← he,exp_re,norm_exp]
            im_eq := fun t => by simp [← he,exp_im,norm_exp] },fun _ => rfl⟩

end ZeroEvolution
