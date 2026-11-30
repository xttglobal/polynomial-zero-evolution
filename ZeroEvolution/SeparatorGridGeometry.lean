/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SeparatorGrid
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
open Complex Set
namespace ZeroEvolution.SeparatorGrid

def pt (v : Vertex) : ℂ := ⟨v.1,v.2⟩
def line (v w : Vertex) (t : ℝ) : ℂ := pt v+(t:ℂ)*(pt w-pt v)
def UnitStep (v w : Vertex) : Prop :=
  w=(v.1+1,v.2) ∨ w=(v.1-1,v.2) ∨ w=(v.1,v.2+1) ∨ w=(v.1,v.2-1)

theorem UnitStep.symm {v w : Vertex} (h : UnitStep v w) : UnitStep w v := by
  rcases v with ⟨i,j⟩
  rcases h with rfl|rfl|rfl|rfl <;> simp [UnitStep]
theorem unitStep_dart (d : Dart) : UnitStep (start d) (stop d) := by
  rcases d with ⟨⟨x,y⟩,i⟩
  fin_cases i <;> simp [UnitStep,start,stop,Prod.mk_add_mk]

private def coordCode (x : ℝ) : ℤ := ⌊x⌋+⌈x⌉
private def edgeCode (x : ℂ) : Vertex := (coordCode x.re,coordCode x.im)
private theorem code_int (a : ℤ) : coordCode a = a+a := by simp [coordCode]

private theorem code_pos (a : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    coordCode (a+t) = a+(a+1) := by
  have h₁ : ⌊(a:ℝ)+t⌋=a := Int.floor_eq_iff.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h₂ : ⌈(a:ℝ)+t⌉=a+1 := Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [ht.1],by push_cast; linarith [ht.2]⟩
  simp [coordCode,h₁,h₂]

private theorem code_neg (a : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    coordCode (a-t) = a+(a-1) := by
  have h₁ : ⌊(a:ℝ)-t⌋=a-1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.2],by push_cast; linarith [ht.1]⟩
  have h₂ : ⌈(a:ℝ)-t⌉=a := Int.ceil_eq_iff.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  simp [coordCode,h₁,h₂,add_comm]

/-- The sum of floor and ceiling in each coordinate identifies the midpoint
of an open lattice edge. At its initial vertex it is twice the vertex. -/
private theorem code_line {v w : Vertex} (h : UnitStep v w) {t : ℝ} (ht : t ∈ Ico 0 1) :
    edgeCode (line v w t) = if t=0 then v+v else v+w := by
  rcases v with ⟨i,j⟩
  by_cases h₀ : t=0
  · subst t; simp [line,pt,edgeCode,code_int,Prod.mk_add_mk]
  have h' : t ∈ Ioo 0 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h₀),ht.2⟩
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [line,pt,edgeCode,Prod.mk_add_mk,h₀,Complex.mul_re,Complex.mul_im,
      code_int,code_pos _ h',sub_eq_add_neg] <;> simpa only [← sub_eq_add_neg] using code_neg _ h'

private theorem step_midpoint_ne_vertex {v w : Vertex} (h : UnitStep v w) (z : Vertex) :
    v+w ≠ z+z := by
  rcases v with ⟨i,j⟩; rcases z with ⟨k,l⟩
  rcases h with rfl|rfl|rfl|rfl <;> simp [Prod.mk_add_mk] <;> omega

private theorem same_midpoint {v w u s : Vertex} (h₁ : UnitStep v w) (h₂ : UnitStep u s)
    (he : v+w=u+s) : (v=u ∧ w=s) ∨ (v=s ∧ w=u) := by
  rcases v with ⟨i,j⟩; rcases u with ⟨k,l⟩
  rcases h₁ with rfl|rfl|rfl|rfl <;> rcases h₂ with rfl|rfl|rfl|rfl <;>
    simp [Prod.mk_add_mk] at he ⊢ <;> omega

theorem dart_eq_of_ends {d e : Dart} (h : start d=start e) (h' : stop d=stop e) : d=e := by
  rcases d with ⟨⟨i,j⟩,a⟩; rcases e with ⟨⟨k,l⟩,b⟩
  fin_cases a <;> fin_cases b <;> simp [start,stop,Prod.mk_add_mk] at h h' ⊢ <;> omega

theorem boundary_ends_unique {S : Finset Vertex} {d e : Dart} (hd : d ∈ boundary S) (he : e ∈ boundary S)
    (h : (start d=start e ∧ stop d=stop e) ∨ (start d=stop e ∧ stop d=start e)) : d=e := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · exact dart_eq_of_ends h h'
  · have eq : d=flip e := dart_eq_of_ends (by simpa using h) (by simpa using h')
    exact ((mem_boundary.mp he).2 (eq ▸ (mem_boundary.mp hd).1)).elim

theorem pt_injective : Function.Injective pt := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have h₁ : (i:ℝ)=(k:ℝ) := congrArg Complex.re h
  have h₂ : (j:ℝ)=(l:ℝ) := congrArg Complex.im h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

/-- Only a common starting vertex or a common unoriented edge can cause
two half-open lattice edges to meet. -/
theorem line_collision {v w u s : Vertex} (h₁ : UnitStep v w) (h₂ : UnitStep u s)
    {a b : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) (he : line v w a = line u s b) :
    (v=u ∧ a=b) ∨ (v=s ∧ w=u) := by
  have h := congrArg edgeCode he
  rw [code_line h₁ ha,code_line h₂ hb] at h
  by_cases h₀ : a=0
  · by_cases h₀' : b=0
    · subst a; subst b
      exact Or.inl ⟨pt_injective (by simpa [line] using he),rfl⟩
    · exact ((step_midpoint_ne_vertex h₂ v) (by simpa [h₀,h₀'] using h.symm)).elim
  by_cases h₀' : b=0
  · exact ((step_midpoint_ne_vertex h₁ u) (by simpa [h₀,h₀'] using h)).elim
  rcases same_midpoint h₁ h₂ (by simpa [h₀,h₀'] using h) with ⟨rfl,rfl⟩|e
  · have hn : w ≠ v := by
      rcases v with ⟨i,j⟩; rcases h₁ with rfl|rfl|rfl|rfl <;> simp
    have he' : (a:ℂ)*(pt w-pt v)=(b:ℂ)*(pt w-pt v) := add_left_cancel he
    exact Or.inl ⟨rfl,Complex.ofReal_injective (mul_right_cancel₀ (sub_ne_zero.mpr (pt_injective.ne hn)) he')⟩
  · exact Or.inr e

end ZeroEvolution.SeparatorGrid
