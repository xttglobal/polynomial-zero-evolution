/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

noncomputable section
open Finset Set SimpleGraph
namespace ZeroEvolution.SeparatorGrid

abbrev Vertex := ℤ × ℤ
abbrev Dart := Vertex × Fin 4

def start (d : Dart) : Vertex := d.1 + ![(0,0),(1,0),(1,1),(0,1)] d.2
def stop (d : Dart) : Vertex := d.1 + ![(1,0),(1,1),(0,1),(0,0)] d.2
def flip (d : Dart) : Dart := (d.1 + ![(0,-1),(1,0),(0,1),(-1,0)] d.2, ![2,3,0,1] d.2)

@[simp] theorem flip_flip (d : Dart) : flip (flip d) = d := by
  rcases d with ⟨⟨x,y⟩,i⟩
  fin_cases i <;> simp [flip,Prod.mk_add_mk]
@[simp] theorem start_flip (d : Dart) : start (flip d) = stop d := by
  rcases d with ⟨⟨x,y⟩,i⟩
  fin_cases i <;> simp [start,stop,flip,Prod.mk_add_mk]
@[simp] theorem stop_flip (d : Dart) : stop (flip d) = start d := by rw [← start_flip,flip_flip]
theorem start_ne_stop (d : Dart) : start d ≠ stop d := by
  rcases d with ⟨⟨x,y⟩,i⟩
  fin_cases i <;> simp [start,stop,Prod.mk_add_mk]

def darts (S : Finset Vertex) : Finset Dart := S.product Finset.univ
def boundary (S : Finset Vertex) : Finset Dart := (darts S).filter fun d => (flip d).1 ∉ S
@[simp] theorem mem_boundary {S : Finset Vertex} {d : Dart} : d ∈ boundary S ↔ d.1 ∈ S ∧ (flip d).1 ∉ S := by
  simp [boundary,darts]

/-- The sum of a vertex gradient around the complete boundary vanishes.
Interior oppositely oriented edges cancel pairwise. -/
theorem sum_boundary_delta (S : Finset Vertex) (f : Vertex → ℤ) :
    ∑ d ∈ boundary S, (f (stop d)-f (start d)) = 0 := by
  let F (d : Dart) := f (stop d)-f (start d)
  have cell (a : Vertex) : ∑ i : Fin 4, F (a,i) = 0 := by
    rw [Fin.sum_univ_four]
    change (f (a+(1,0))-f (a+(0,0)))+(f (a+(1,1))-f (a+(1,0)))+
      (f (a+(0,1))-f (a+(1,1)))+(f (a+(0,0))-f (a+(0,1)))=0
    ring
  have all : ∑ d ∈ darts S, F d = 0 := by
    change ∑ d ∈ S.product (Finset.univ : Finset (Fin 4)), F d = 0
    exact (Finset.sum_product S (Finset.univ : Finset (Fin 4)) F).trans (by simp only [cell,sum_const_zero])
  let T := (darts S).filter fun d => ¬ (flip d).1 ∉ S
  have interior : ∑ d ∈ T, F d = 0 := by
    apply sum_involution (fun d _ => flip d)
    · intro d _; simp [F]
    · rintro d _ h eq
      have he := congrArg start eq
      rw [start_flip] at he
      simp [F,he] at h
    · intro d hd; simpa [T,darts,and_comm] using hd
    · intro d _; exact flip_flip d
  have h := sum_filter_add_sum_filter_not (darts S) (fun d => (flip d).1 ∉ S) F
  change (∑ d ∈ boundary S, F d)+(∑ d ∈ T, F d)=_ at h
  simpa only [interior,add_zero,all] using h

/-- Every oriented boundary edge belongs to a simple polygonal circuit.
The walk here returns from its head to its tail and uses only the other
boundary edges. -/
def remainderGraph (S : Finset Vertex) (e : Dart) : SimpleGraph Vertex where
  Adj x y := ∃ d ∈ boundary S, d ≠ e ∧ ((start d=x ∧ stop d=y) ∨ (start d=y ∧ stop d=x))
  symm := by
    constructor
    rintro x y ⟨d,hd,hn,h⟩
    exact ⟨d,hd,hn,h.symm⟩
  loopless := by
    constructor
    intro x
    rintro ⟨d,_,_,h|h⟩ <;> exact start_ne_stop d (h.1.trans h.2.symm)

theorem exists_boundary_return {S : Finset Vertex} {e : Dart} (he : e ∈ boundary S) :
    ∃ p : (remainderGraph S e).Walk (stop e) (start e), p.IsPath := by
  classical
  apply Reachable.exists_isPath
  by_contra hn
  let G := remainderGraph S e
  let f (x : Vertex) : ℤ := if G.Reachable (stop e) x then 1 else 0
  have hs : f (stop e)=1 := if_pos Reachable.rfl
  have ht : f (start e)=0 := if_neg hn
  have hdelta (d : Dart) (hd : d ∈ boundary S) (hne : d ≠ e) :
      f (stop d)-f (start d)=0 := by
    have adj : G.Adj (start d) (stop d) := ⟨d,hd,hne,Or.inl ⟨rfl,rfl⟩⟩
    have eq : G.Reachable (stop e) (stop d) ↔ G.Reachable (stop e) (start d) :=
      ⟨fun h => h.trans adj.symm.reachable,fun h => h.trans adj.reachable⟩
    simp only [f,eq,sub_self]
  have H := sum_boundary_delta S f
  rw [sum_eq_single_of_mem e he hdelta,hs,ht] at H
  norm_num at H

end ZeroEvolution.SeparatorGrid
