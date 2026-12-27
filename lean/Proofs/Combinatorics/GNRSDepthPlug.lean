import Proofs.Combinatorics.GNRSDepthFanMesh

/-!
# Closing one boundary component of a mesh

A fan and the old mesh meet on the entire boundary cycle and
nowhere else. Gluing a full cycle decreases the Euler parameter
by one. No orientations of the old polygons enter the formula.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Relation Disc
variable {J K W : Type u} {P : J → V → V → Prop} {Q : K → V → V → Prop}
  {S T : Set V} {d e n : ℕ} {x y z t u v : V} {i j k : J}

variable {p : V} {L : List V}

namespace Mesh
variable (M : Mesh S P d) (nd : L.Nodup) (long : 3 ≤ L.length) (fresh : p ∉ S)
  (rim : ∀ ⦃x y⦄, Border L x y → Exposed P x y)

theorem rim_count [Finite V] (h : L.Nodup) (s : 3 ≤ L.length) :
    {e : V × V | Border L e.1 e.2}.ncard = 2*(nodes L).ncard := by
  let A := {e : V × V | Next L e.1 e.2}
  let B := {e : V × V | Next L e.2 e.1}
  have ds : Disjoint A B := Set.disjoint_left.mpr fun _ a b => Next.asymm a h s b
  change (A ∪ B).ncard = _
  rw [Set.ncard_union_eq ds,Next.card h (by omega),Fan.backwards h s,nodes_ncard h]
  omega

include M long rim

theorem rim_sub : nodes L ⊆ S := by
  intro x hx
  obtain ⟨y,e⟩ := Next.out (by omega) (mem_nodes.mp hx)
  exact M.first (rim (.inl e)).side

include fresh

theorem fan_common :
    Side P x y ∧ Side (polygons (fan p L)) x y ↔ Border L x y := by
  rw [Fan.sides long]
  refine ⟨?_,fun e => ⟨(rim e).side,.inl e⟩⟩
  rintro ⟨h,e|⟨rfl,_⟩|⟨_,rfl⟩⟩
  · exact e
  · exact (fresh (M.first h)).elim
  exact (fresh (M.last h)).elim

omit M fresh in
theorem fan_sides :
    Side (glue P (polygons (fan p L))) x y ↔
      Side P x y ∨ x = p ∧ y ∈ L ∨ x ∈ L ∧ y = p := by
  rw [Joint.side,Fan.sides long]
  exact ⟨fun e => e.elim Or.inl (Or.imp_left fun g => (rim g).side),Or.imp_right Or.inr⟩

variable [Finite V]
include nd

theorem fan_joint : Joint S (insert p (nodes L)) P (polygons (fan p L)) := by
  have off : p ∉ L := fun m => fresh (M.rim_sub long rim m)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil L (by intro e; simp [e] at long)
    exact ⟨x,M.rim_sub long rim h,.inr h⟩
  · intro x hx hy
    obtain ⟨y,e⟩ := Next.out (by omega)
      (mem_nodes.mp (hy.resolve_left (fun h => fresh (h ▸ hx))))
    exact ⟨y,(M.fan_common long fresh rim).mpr (.inl e)⟩
  intro x y h k
  have e := (M.fan_common long fresh rim).mp ⟨h,k⟩
  exact ⟨rim e,(Fan.border nd long off).mpr e⟩

theorem fan_border :
    Exposed (glue P (polygons (fan p L))) x y ↔ Exposed P x y ∧ ¬Border L x y := by
  have off : p ∉ L := fun m => fresh (M.rim_sub long rim m)
  rw [Joint.border,Fan.border nd long off]
  constructor
  · rintro (⟨h,g⟩|⟨e,g⟩)
    · exact ⟨h,fun e => g ((M.fan_common long fresh rim).mpr e).2⟩
    exact (g (rim e).side).elim
  exact fun ⟨h,g⟩ => .inl ⟨h,fun e => g ((M.fan_common long fresh rim).mp ⟨h.side,e⟩)⟩

/-- Plug the specified cycle, adding the pole as one new vertex. -/
theorem plug (eq : n+1 = d) :
    Mesh (insert p S) (glue P (polygons (fan p L))) n := by
  have sub := M.rim_sub long rim
  have off : p ∉ L := fun m => fresh (sub m)
  have inside : S ∩ insert p (nodes L) = nodes L := by
    ext x
    exact ⟨fun ⟨h,g⟩ => g.resolve_left (fun e => fresh (e ▸ h)),fun m => ⟨sub m,.inr m⟩⟩
  have union : S ∪ insert p (nodes L) = insert p S := by
    ext
    rw [Set.mem_union,Set.mem_insert_iff,Set.mem_insert_iff]
    exact ⟨fun m => m.elim Or.inr (Or.imp_right fun h => sub h),
      fun m => m.elim (fun h => .inr (.inl h)) Or.inl⟩
  have count : arrows P ∩ arrows (polygons (fan p L)) =
      {e : V × V | Border L e.1 e.2} := by
    ext
    exact M.fan_common long fresh rim
  rw [← union]
  apply (M.fan_joint nd long fresh rim).join M (Fan.mesh nd long off)
  rw [inside,count,rim_count nd long]
  omega

#print axioms rim_count
#print axioms rim_sub
#print axioms fan_common
#print axioms fan_sides
#print axioms fan_joint
#print axioms fan_border
#print axioms plug

end Mesh
end GNRS.Depth
