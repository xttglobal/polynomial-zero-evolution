/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SeparatorCircuit

noncomputable section
open Filter Set Complex Real
open scoped Topology
namespace ZeroEvolution.SeparatorGrid

def center (a : Vertex) : ℂ := ⟨(a.1:ℝ)+1/2,(a.2:ℝ)+1/2⟩

theorem integer_le_of_half {b a : ℤ} (h : (b:ℝ) ≤ (a:ℝ)+1/2) : b ≤ a := by
  by_contra! hn
  have h' : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (show a+1 ≤ b by omega)
  linarith

private theorem integer_cell_at_half {b a : ℤ} (h : (b:ℝ) ≤ (a:ℝ)+1/2)
    (h' : (a:ℝ)+1/2 ≤ (b:ℝ)+1) : b=a := by
  have := integer_le_of_half h
  have := integer_le_of_half (b := a) (a := b) (by linarith)
  omega

private theorem integer_ne_half (b a : ℤ) : (b:ℝ) ≠ (a:ℝ)+1/2 := by
  intro h
  have := integer_cell_at_half h.le (by linarith)
  subst b
  linarith

/-- A leftward horizontal ray from the center of a leftmost cell crosses
just that cell's left vertical edge. -/
theorem ray_forces_left_edge {S : Finset Vertex} {a : Vertex}
    (hmin : ∀ b ∈ S, a.1 ≤ b.1) {d : Dart} (hd : d ∈ boundary S) {u : ℝ} (hu : u ∈ Icc 0 1)
    (hr : (line (start d) (stop d) u).re ≤ (center a).re)
    (hi : (line (start d) (stop d) u).im = (center a).im) : d = (a,3) := by
  rcases d with ⟨⟨i,j⟩,k⟩; rcases a with ⟨x,y⟩
  have hI := hmin _ (mem_boundary.mp hd).1
  change x ≤ i at hI
  have hI' : (x:ℝ) ≤ i := by exact_mod_cast hI
  fin_cases k <;> simp [line,start,stop,pt,center,Prod.mk_add_mk,Complex.mul_re,Complex.mul_im] at hr hi ⊢
  · exact (integer_ne_half j y (by linarith)).elim
  · linarith
  · exact (integer_ne_half (j+1) y (by push_cast; linarith)).elim
  · exact ⟨le_antisymm (integer_le_of_half (by linarith)) hI,integer_cell_at_half
      (by linarith [hu.2]) (by linarith [hu.1])⟩

private theorem transition_half : Real.smoothTransition (1/2) = 1/2 := by
  unfold Real.smoothTransition
  rw [show (1:ℝ)-1/2=1/2 by norm_num]
  have hp := expNegInvGlue.pos_of_pos (show (0:ℝ)<1/2 by norm_num)
  field_simp
  ring

private def seam (n : ℕ) := ((n:ℝ)-1/2)/n

private theorem seam_spec {n : ℕ} (hn : 0 < n) :
    0 < seam n ∧ seam n < 1 ∧ (n:ℝ)*seam n=(n:ℝ)-1/2 := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hg : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold seam
  exact ⟨div_pos (by linarith) hp,(div_lt_one hp).mpr (by linarith),by field_simp⟩

private theorem last_edge {S : Finset Vertex} {a : Vertex} (P : Circuit S a) {t : ℝ}
    (ht : (P.n:ℝ)*t ∈ Icc ((P.n:ℝ)-1) P.n) :
    (P.path t - center a).re = -1/2 ∧ (P.path t-center a).im =
      1/2-Real.smoothTransition ((P.n:ℝ)*t-((P.n:ℝ)-1)) := by
  have H := polygonPath_on (fun i => pt (P.v i)) ((P.n:ℤ)-1) (s := P.n*t)
    (by push_cast; simpa using ht)
  change P.path t = _ at H
  rw [P.top,sub_add_cancel,show P.v (P.n:ℤ)=P.v 0 by simpa using P.periodic 0,P.bottom] at H
  rcases a with ⟨i,j⟩
  constructor <;> simp [H,center,pt,Complex.mul_re,Complex.mul_im] <;> ring

private theorem slit_except_at_seam {S : Finset Vertex} {a : Vertex} (P : Circuit S a)
    (hmin : ∀ b ∈ S, a.1 ≤ b.1) {s : ℝ} (hs : s ∈ Ico 0 1) (hseam : s ≠ seam P.n) :
    P.path s-center a ∈ slitPlane := by
  have hn := P.three
  have hn' : (0:ℝ)<P.n := by exact_mod_cast (show 0 < P.n by omega)
  by_contra h
  have hxr : (P.path s).re ≤ (center a).re := by
    by_contra! ho
    exact h (Or.inl (by simpa using sub_pos.mpr ho))
  have hxi : (P.path s).im = (center a).im := by
    by_contra ho
    exact h (Or.inr (by simpa using sub_ne_zero.mpr ho))
  let x := (P.n:ℝ)*s
  let i := ⌊x⌋
  have hI : i ∈ Ico (0:ℤ) P.n := ⟨Int.floor_nonneg.mpr (mul_nonneg hn'.le hs.1),
    Int.floor_lt.mpr (by dsimp [x]; push_cast; nlinarith [mul_lt_mul_of_pos_left hs.2 hn'])⟩
  by_cases hi : i < (P.n:ℤ)-1
  · let b := Real.smoothTransition (x-i)
    have hb : b ∈ Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    have he : P.path s=line (P.v i) (P.v (i+1)) b := rfl
    obtain ⟨d,hd,hne,hdir⟩ := P.other i ⟨hI.1,hi⟩
    apply hne
    rcases hdir with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ray_forces_left_edge hmin hd hb (by rwa [h₁,h₂,← he]) (by rwa [h₁,h₂,← he])
    · have hr : P.path s = line (start d) (stop d) (1-b) := by rw [he,h₁,h₂]; unfold line; push_cast; ring
      exact ray_forces_left_edge hmin hd ⟨by linarith [hb.2],by linarith [hb.1]⟩ (hr ▸ hxr) (hr ▸ hxi)
  · have ei : i=(P.n:ℤ)-1 := by have upper := hI.2; omega
    have hl := Int.floor_le x
    have hr := Int.lt_floor_add_one x
    change (i:ℝ) ≤ x at hl
    change x < (i:ℝ)+1 at hr
    rw [ei] at hl hr
    push_cast at hl hr
    have hi' := (last_edge P (t := s) ⟨hl,by dsimp [x] at hr; linarith⟩).2
    rw [sub_im,hxi,sub_self] at hi'
    have he := smoothTransition_strictMonoOn.injOn
      (show x-((P.n:ℝ)-1) ∈ Icc 0 1 by constructor <;> linarith)
      (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      (by rw [transition_half]; change Real.smoothTransition ((P.n:ℝ)*s-((P.n:ℝ)-1))=1/2; linarith)
    apply hseam
    rw [seam,eq_div_iff hn'.ne']
    dsimp [x] at he
    linarith [mul_comm (P.n:ℝ) s]

theorem Circuit.positive_center {S : Finset Vertex} {a : Vertex} (P : Circuit S a)
    (hmin : ∀ b ∈ S, a.1 ≤ b.1) : PositiveLogLift P.path (center a) := by
  have hn := P.three
  have hp : (0:ℝ)<P.n := by exact_mod_cast (show 0 < P.n by omega)
  let s := seam P.n
  obtain ⟨hs₀,hs₁,hs⟩ := seam_spec (by omega : 0 < P.n)
  let G (t : ℝ) := P.path (t+s)-center a
  have hper : Function.Periodic G 1 := fun t => by simp only [G,add_right_comm t 1 s,P.path_periodic (t+s)]
  have hslit (t : ℝ) (ht : t ∈ Ioo 0 1) : G t ∈ slitPlane := by
    by_cases h : t+s<1
    · exact slit_except_at_seam P hmin ⟨by linarith [ht.1],h⟩ (by linarith [ht.1])
    · have e : P.path (t+s)=P.path (t+s-1) := by simpa using P.path_periodic (t+s-1)
      dsimp [G]; rw [e]
      exact slit_except_at_seam P hmin ⟨by linarith,by linarith [ht.2]⟩ (by linarith [ht.2])
  have hcut := last_edge P (t := s) (by rw [hs]; constructor <;> linarith)
  have hzero : (G 0).re = -1/2 ∧ (G 0).im=0 := by
    have shift : (P.n:ℝ)*s-((P.n:ℝ)-1)=1/2 := by rw [hs]; ring
    rw [shift,transition_half,sub_self] at hcut
    simpa only [G,zero_add] using hcut
  have hnG (t : ℝ) : G t ≠ 0 := by
    obtain ⟨u,hu,e⟩ := hper.exists_mem_Ico₀ zero_lt_one t
    rw [e]
    rcases hu.1.eq_or_lt with h|h
    · rw [← h]; intro e
      have impossible := hzero.1
      rw [e] at impossible
      norm_num at impossible
    · exact slitPlane_ne_zero (hslit u ⟨h,hu.2⟩)
  have hc : Continuous G := (P.path_smooth.continuous.comp (continuous_id.add_const s)).sub continuous_const
  have lim (t : ℝ) : (P.n:ℝ)*(t+s)=(P.n:ℝ)*t+((P.n:ℝ)-1/2) := by rw [mul_add,hs]
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), (G t).im<0 := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1/(2*(P.n:ℝ)) by positivity)] with t ht
    have h := (lt_div_iff₀ (show 0<2*(P.n:ℝ) by positivity)).mp ht.2
    have ht' := mul_pos hp ht.1
    have hi := (last_edge P (t := t+s) (by rw [lim]; constructor <;> nlinarith)).2
    have hh := smoothTransition_strictMonoOn (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      (show (P.n:ℝ)*(t+s)-((P.n:ℝ)-1) ∈ Icc 0 1 by rw [lim]; constructor <;> nlinarith)
      (by rw [lim]; nlinarith)
    rw [transition_half] at hh
    change (P.path (t+s)-center a).im < 0
    linarith
  have hl : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 ≤ (G t).im := by
    have width : 0 < 1/(2*(P.n:ℝ)) := by positivity
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (1:ℝ) width)] with t ht
    have h := (lt_div_iff₀ (show 0<2*(P.n:ℝ) by positivity)).mp (show 1-t < 1/(2*(P.n:ℝ)) by linarith [ht.1])
    have ht' := mul_neg_of_pos_of_neg hp (sub_neg.mpr ht.2)
    have hi := (last_edge P (t := (t-1)+s) (by rw [lim]; constructor <;> nlinarith)).2
    have hh := Real.smoothTransition.monotone (show (P.n:ℝ)*((t-1)+s)-((P.n:ℝ)-1) ≤ 1/2 by rw [lim]; nlinarith)
    rw [transition_half] at hh
    change 0 ≤ (P.path (t+s)-center a).im
    rw [show P.path (t+s)=P.path ((t-1)+s) by simpa [sub_add_eq_add_sub,add_sub_cancel_right] using P.path_periodic ((t-1)+s),hi]
    linarith
  obtain ⟨f,hf,he,hw⟩ := positiveLogLift_of_single_crossing G hc hper hnG (by linarith [hzero.1]) hzero.2 hslit hr hl
  exact ⟨fun t => f (t-s),hf.comp (continuous_id.sub continuous_const),fun t => by simpa [G] using he (t-s),
    fun t => by simpa [sub_add_eq_add_sub] using hw (t-s)⟩

end ZeroEvolution.SeparatorGrid
