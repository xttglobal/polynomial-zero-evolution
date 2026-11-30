/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SeparatorPolygon
import ZeroEvolution.SeparatorGridGeometry
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

noncomputable section
open Filter Set Complex
open scoped Topology
namespace ZeroEvolution.SeparatorGrid

/-- A cyclic enumeration of distinct lattice vertices carrying boundary
edges. The final edge points down the left side of the distinguished cell. -/
structure Circuit (S : Finset Vertex) (a : Vertex) where
  n : ℕ
  three : 3 ≤ n
  v : ℤ → Vertex
  periodic : Function.Periodic v n
  distinct : InjOn v (Ico (0:ℤ) n)
  edge : ∀ i ∈ Ico (0:ℤ) n, ∃ d ∈ boundary S,
    (start d=v i ∧ stop d=v (i+1)) ∨ (start d=v (i+1) ∧ stop d=v i)
  bottom : v 0=a
  top : v (n-1)= (a.1,a.2+1)
  other : ∀ i ∈ Ico (0:ℤ) ((n:ℤ)-1), ∃ d ∈ boundary S, d ≠ (a,3) ∧
    ((start d=v i ∧ stop d=v (i+1)) ∨ (start d=v (i+1) ∧ stop d=v i))

theorem exists_circuit {S : Finset Vertex} (a : Vertex) (he : (a,3) ∈ boundary S) : Nonempty (Circuit S a) := by
  let e : Dart := (a,3)
  obtain ⟨p,hp⟩ := exists_boundary_return he
  have hstop : stop e = a := by simp [e,stop]
  have hstart : start e = (a.1,a.2+1) := by cases a; simp [e,start,Prod.mk_add_mk]
  have hn : 2 ≤ p.length := by
    by_contra! h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|h
    · have h0 : p.length=0 := by omega
      have eq := p.getVert_length
      rw [h0,p.getVert_zero] at eq
      exact start_ne_stop e eq.symm
    · have H := p.adj_getVert_succ (i := 0) (by omega)
      rw [p.getVert_zero,zero_add,← h,p.getVert_length] at H
      obtain ⟨d,hd,hne,hd'⟩ := H
      exact hne (boundary_ends_unique hd he hd'.symm)
  let m := p.length+1
  let v (i : ℤ) := p.getVert ((i%(m:ℤ)).toNat)
  have hvo {i : ℤ} (hi : i ∈ Ico (0:ℤ) m) : v i = p.getVert i.toNat := by
    simp [v,Int.emod_eq_of_lt hi.1 hi.2]
  have hper : Function.Periodic v (m:ℤ) := fun i => by simp [v]
  have h0 : v 0 = a := by simpa only [v,Int.zero_emod,Int.toNat_zero,p.getVert_zero] using hstop
  have htop : v ((m:ℤ)-1)=(a.1,a.2+1) := by
    have len : (p.length:ℤ) ∈ Ico (0:ℤ) m := ⟨by positivity,by dsimp only [m]; omega⟩
    rw [show (m:ℤ)-1=(p.length:ℤ) by dsimp [m]; omega,hvo len]
    simpa using (p.getVert_length.trans hstart)
  have hstep (i : ℤ) (hi : i ∈ Ico (0:ℤ) ((m:ℤ)-1)) : ∃ d ∈ boundary S, d ≠ (a,3) ∧
      ((start d=v i ∧ stop d=v (i+1)) ∨ (start d=v (i+1) ∧ stop d=v i)) := by
    obtain ⟨hi₀,hi₁⟩ := hi
    have hm : (m:ℤ)=(p.length:ℤ)+1 := by simp [m]
    have hI : i.toNat < p.length := by omega
    have h := p.adj_getVert_succ hI
    rw [hvo (by constructor <;> omega : i ∈ Ico (0:ℤ) m),hvo (by constructor <;> omega : i+1 ∈ Ico (0:ℤ) m),
      show (i+1).toNat = i.toNat+1 by omega]
    exact h
  refine ⟨⟨m,by dsimp [m]; omega,v,hper,?_,?_,h0,htop,hstep⟩⟩
  · intro i hi j hj hij
    rw [hvo hi,hvo hj] at hij
    obtain ⟨hi₀,hi₁⟩ := hi
    obtain ⟨hj₀,hj₁⟩ := hj
    have hm : (m:ℤ)=(p.length:ℤ)+1 := by simp [m]
    have eq := hp.getVert_injOn (by omega : i.toNat ≤ p.length)
      (by omega : j.toNat ≤ p.length) hij
    omega
  · intro i hi
    by_cases h : i < (m:ℤ)-1
    · obtain ⟨d,hd,_,H⟩ := hstep i ⟨hi.1,h⟩
      exact ⟨d,hd,H⟩
    · have eq : i=(m:ℤ)-1 := by have := hi.2; omega
      rw [eq,sub_add_cancel,show v (m:ℤ)=v 0 by simpa using hper 0,h0,htop]
      exact ⟨e,he,Or.inl ⟨hstart,hstop⟩⟩

def Circuit.path {S : Finset Vertex} {a : Vertex} (P : Circuit S a) (t : ℝ) :=
  polygonPath (fun i => pt (P.v i)) (P.n*t)

theorem Circuit.path_smooth {S : Finset Vertex} {a : Vertex} (P : Circuit S a) :
    ContDiff ℝ (⊤ : ℕ∞) P.path := (polygonPath_smooth _).comp (contDiff_const.mul contDiff_id)

theorem Circuit.path_periodic {S : Finset Vertex} {a : Vertex} (P : Circuit S a) :
    Function.Periodic P.path 1 := by
  intro t
  unfold path
  rw [mul_add,mul_one]
  exact_mod_cast polygonPath_periodic (m := (P.n:ℤ)) (P.periodic.comp pt) ((P.n:ℝ)*t)

theorem Circuit.path_simple {S : Finset Vertex} {a : Vertex} (P : Circuit S a) :
    InjOn P.path (Ico 0 1) := by
  have hm := P.three
  apply polygonPath_simple _ (by omega : 0 < P.n)
  intro i hi j hj t ht u hu e
  have hstep (k : ℤ) (hk : k ∈ Ico (0:ℤ) P.n) : UnitStep (P.v k) (P.v (k+1)) := by
    obtain ⟨d,_,h|h⟩ := P.edge k hk
    · rw [← h.1,← h.2]; exact unitStep_dart d
    · rw [← h.2,← h.1]; exact (unitStep_dart d).symm
  rcases line_collision (hstep i hi) (hstep j hj) ht hu e with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨P.distinct hi hj h,h'⟩
  · let next (k : ℤ) := if k+1=P.n then 0 else k+1
    have hnext k (hk : k ∈ Ico (0:ℤ) P.n) :
        next k ∈ Ico (0:ℤ) P.n ∧ P.v (next k)=P.v (k+1) := by
      obtain ⟨hk₀,hk₁⟩ := hk
      dsimp [next]
      split_ifs with h
      · exact ⟨⟨le_rfl,by omega⟩,by rw [h]; simpa using (P.periodic 0).symm⟩
      · exact ⟨⟨by omega,by omega⟩,rfl⟩
    have he₁ := P.distinct hi (hnext j hj).1 (h.trans (hnext j hj).2.symm)
    have he₂ := P.distinct (hnext i hi).1 hj ((hnext i hi).2.trans h')
    obtain ⟨hi₀,hi₁⟩ := hi
    obtain ⟨hj₀,hj₁⟩ := hj
    have := P.three
    dsimp [next] at he₁ he₂
    split_ifs at he₁ he₂ <;> omega

theorem Circuit.range_on_edges {S : Finset Vertex} {a : Vertex} (P : Circuit S a) (t : ℝ) :
    ∃ d ∈ boundary S, ∃ u ∈ Icc (0:ℝ) 1, P.path t=line (start d) (stop d) u := by
  obtain ⟨s,hs,he⟩ := P.path_periodic.exists_mem_Ico₀ zero_lt_one t
  let x := (P.n:ℝ)*s
  let k := ⌊x⌋
  have hn := P.three
  have hm : (0:ℝ)<P.n := by exact_mod_cast (show 0 < P.n by omega)
  have hk : k ∈ Ico (0:ℤ) P.n := ⟨Int.floor_nonneg.mpr (mul_nonneg hm.le hs.1),
    Int.floor_lt.mpr (by dsimp [x]; push_cast; nlinarith [mul_lt_mul_of_pos_left hs.2 hm])⟩
  let b := Real.smoothTransition (x-k)
  have hb : b ∈ Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have e : P.path t = line (P.v k) (P.v (k+1)) b := he
  obtain ⟨d,hd,h|h⟩ := P.edge k hk
  · exact ⟨d,hd,b,hb,by rwa [h.1,h.2]⟩
  · refine ⟨d,hd,1-b,⟨by linarith [hb.2],by linarith [hb.1]⟩,?_⟩
    rw [e,h.1,h.2]
    unfold line; push_cast; ring

end ZeroEvolution.SeparatorGrid
