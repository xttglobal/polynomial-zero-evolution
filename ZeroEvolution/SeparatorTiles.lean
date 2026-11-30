/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SeparatorRay
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Int.Interval

noncomputable section
open Set Filter Complex Real Metric
open scoped Topology
namespace ZeroEvolution.SeparatorGrid

def tile (u : Vertex) := {z : ℂ | z.re ∈ Icc (u.1:ℝ) ((u.1:ℝ)+1) ∧ z.im ∈ Icc (u.2:ℝ) ((u.2:ℝ)+1)}

theorem center_mem_tile (u : Vertex) : center u ∈ tile u := by
  simp only [center,tile,mem_setOf_eq,mem_Icc]; constructor <;> constructor <;> linarith

theorem boundary_line_mem (d : Dart) {t : ℝ} (ht : t ∈ Icc 0 1) :
    line (start d) (stop d) t ∈ tile d.1 ∧ line (start d) (stop d) t ∈ tile (flip d).1 := by
  rcases d with ⟨⟨i,j⟩,k⟩
  fin_cases k <;>
    simp [start,stop,flip,line,pt,tile,Complex.mul_re,Complex.mul_im,Prod.mk_add_mk] <;>
    constructor <;> first | exact ht.1 | exact ht.2

theorem tile_diameter (u : Vertex) {x y : ℂ} (hx : x ∈ tile u) (hy : y ∈ tile u) : dist x y ≤ 2 := by
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [sub_re,sub_im]
  have hb {a b i : ℝ} (h : a ∈ Icc i (i+1)) (h' : b ∈ Icc i (i+1)) : |a-b| ≤ 1 := by
    apply abs_le.mpr; constructor <;> linarith [h.1,h.2,h'.1,h'.2]
  linarith [hb hx.1 hy.1,hb hx.2 hy.2]

/-- All cells meeting a compact obstacle form a finite set. -/
theorem finite_touched_tiles {K : Set ℂ} (hK : IsCompact K) :
    {u : Vertex | (tile u ∩ K).Nonempty}.Finite := by
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  obtain ⟨N,hN⟩ := exists_int_ge (M+2)
  let I := Finset.Icc (-N) N
  apply ((I ×ˢ I).finite_toSet).subset
  rintro ⟨i,j⟩ ⟨z,hz,hzK⟩
  have hm := hM z hzK
  have b {k : ℤ} {t : ℝ} (ht : t ∈ Icc (k:ℝ) ((k:ℝ)+1)) (bt : |t| ≤ ‖z‖) : k ∈ I := by
    apply Finset.mem_Icc.mpr
    have := abs_le.mp bt
    constructor
    · have h' : (-(N:ℝ)) ≤ k := by linarith [ht.2]
      exact_mod_cast h'
    · have h' : (k:ℝ) ≤ N := by linarith [ht.1]
      exact_mod_cast h'
  exact Finset.mem_product.mpr ⟨b hz.1 (abs_re_le_norm _),b hz.2 (abs_im_le_norm _)⟩

private def dualLine (u v : Vertex) (t : ℝ) := center u+(t:ℂ)*(center v-center u)

/-- A point of a segment joining side-adjacent cell centers belongs only
to those two closed cells, including the shared-edge midpoint. -/
private theorem tile_of_dual_line {u v b : Vertex} (hadj : UnitStep u v) {t : ℝ} (ht : t ∈ Icc 0 1)
    (h : dualLine u v t ∈ tile b) : b=u ∨ b=v := by
  have between (i j k : ℤ) (lo : (i:ℝ)+1/2 ≤ (k:ℝ)+1) (hi : (k:ℝ) ≤ (j:ℝ)+1/2) :
      i ≤ k ∧ k ≤ j := ⟨integer_le_of_half (by linarith),integer_le_of_half hi⟩
  rcases u with ⟨i,j⟩; rcases b with ⟨k,l⟩
  rcases hadj with rfl|rfl|rfl|rfl <;>
    obtain ⟨hr,hi⟩ := h <;>
    simp [dualLine,center,Complex.mul_re,Complex.mul_im] at hr hi <;>
    obtain ⟨xlo,xhi⟩ := hr <;> obtain ⟨ylo,yhi⟩ := hi
  · obtain ⟨h₁,h₂⟩ := between i (i+1) k (by linarith [ht.1]) (by push_cast; linarith [ht.2])
    obtain ⟨h₃,h₄⟩ := between j j l (by linarith) (by linarith)
    simp <;> omega
  · obtain ⟨h₁,h₂⟩ := between (i-1) i k (by push_cast; linarith [ht.2]) (by linarith [ht.1])
    obtain ⟨h₃,h₄⟩ := between j j l (by linarith) (by linarith)
    simp <;> omega
  · obtain ⟨h₁,h₂⟩ := between i i k (by linarith) (by linarith)
    obtain ⟨h₃,h₄⟩ := between j (j+1) l (by linarith [ht.1]) (by push_cast; linarith [ht.2])
    simp <;> omega
  · obtain ⟨h₁,h₂⟩ := between i i k (by linarith) (by linarith)
    obtain ⟨h₃,h₄⟩ := between (j-1) j l (by push_cast; linarith [ht.2]) (by linarith [ht.1])
    simp <;> omega

theorem Circuit.lift_moves_between_cells {S : Finset Vertex} {a u v : Vertex} (P : Circuit S a)
    (hadj : UnitStep u v) (hu : u ∈ S) (hv : v ∈ S) (h : PositiveLogLift P.path (center u)) :
    PositiveLogLift P.path (center v) := by
  let b (s : ℝ) := max 0 (min 1 s)
  let q (s : ℝ) := dualLine u v (b s)
  have hq : Continuous q := by dsimp [q,dualLine,b]; fun_prop
  have h0 : q 0=center u := by simp [q,dualLine,b]
  have h1 : q 1=center v := by simp [q,dualLine,b]
  rw [← h1]
  apply PositiveLogLift.move P.path_smooth.continuous hq P.path_periodic _ (by simpa only [h0] using h)
  intro s t he
  obtain ⟨d,hd,l,hl,he'⟩ := P.range_on_edges t
  have hm := (boundary_line_mem d hl).2
  rw [← he',he] at hm
  have hmem : b s ∈ Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  rcases tile_of_dual_line hadj hmem hm with e|e <;>
    exact (mem_boundary.mp hd).2 (by rwa [e])

/-- In unit mesh coordinates, the closed-cell component touching the
chosen pole has a boundary circuit enclosing that pole and avoiding both
obstacles. It suffices that every cell meeting the first obstacle misses
the second. -/
theorem separate_unit_mesh {K F : Set ℂ} (hc : IsCompact K) (hk : center 0 ∈ K)
    (hsep : ∀ i : Vertex, (tile i ∩ K).Nonempty → Disjoint (tile i) F) :
    ∃ C : EnclosingLoop 0, ∀ t, center 0+C.path t ∉ K ∪ F := by
  classical
  let T := (finite_touched_tiles hc).toFinset
  let r (u v : Vertex) := UnitStep u v ∧ v ∈ T
  let S := T.filter fun v => Relation.ReflTransGen r (0:Vertex) v
  have hT0 : (0:Vertex) ∈ T := (finite_touched_tiles hc).mem_toFinset.mpr ⟨center 0,center_mem_tile _,hk⟩
  have h0 : (0:Vertex) ∈ S := Finset.mem_filter.mpr ⟨hT0,.refl⟩
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image Prod.fst ⟨_,h0⟩
  have he : (a,3) ∈ boundary S := mem_boundary.mpr ⟨ha,fun h => by
    have hh := hmin _ h
    rcases a with ⟨i,j⟩
    simp [flip,Prod.mk_add_mk] at hh⟩
  obtain ⟨P⟩ := exists_circuit a he
  have hm : ∀ v, Relation.ReflTransGen r 0 v → PositiveLogLift P.path (center v) → PositiveLogLift P.path (center 0) := by
    intro v h
    induction h with
    | refl => exact id
    | @tail u v hprev hs ih =>
      have huT : u ∈ T := by
        rcases hprev.cases_tail with h|⟨_,_,hr⟩
        · simpa [h] using hT0
        · exact hr.2
      have hu : u ∈ S := Finset.mem_filter.mpr ⟨huT,hprev⟩
      have hv : v ∈ S := Finset.mem_filter.mpr ⟨hs.2,hprev.tail hs⟩
      exact fun hl => ih (P.lift_moves_between_cells hs.1.symm hv hu hl)
  have hl := hm a (Finset.mem_filter.mp ha).2 (P.positive_center hmin)
  obtain ⟨C,hC⟩ := hl.enclosingLoop P.path_smooth P.path_periodic P.path_simple
  refine ⟨C,fun t => ?_⟩
  rw [hC,show center 0+(P.path t-center 0)=P.path t by abel]
  obtain ⟨d,hd,u,hu,eq⟩ := P.range_on_edges t
  rw [eq]
  obtain ⟨hcell,hother⟩ := boundary_line_mem d hu
  obtain ⟨hS,ho⟩ := mem_boundary.mp hd
  obtain ⟨hT,hr⟩ := Finset.mem_filter.mp hS
  rintro (hK|hF)
  · have hnT : (flip d).1 ∈ T := (finite_touched_tiles hc).mem_toFinset.mpr ⟨_,hother,hK⟩
    apply ho (Finset.mem_filter.mpr ⟨hnT,hr.tail ⟨?_,hnT⟩⟩)
    rcases d with ⟨⟨i,j⟩,k⟩
    fin_cases k <;> simp [UnitStep,flip,Prod.mk_add_mk,sub_eq_add_neg]
  · exact (Set.disjoint_left.mp (hsep _ ((finite_touched_tiles hc).mem_toFinset.mp hT)) hcell hF)

end ZeroEvolution.SeparatorGrid
