import Proofs.Combinatorics.GNRSDepthReserves

/-!
# Keeping one genuine copy of every graph edge

Two meshes may share interior edges, including a boundary edge of
one mesh that lies in the interior of the other. Subdivide the first
copy whenever it is internal, otherwise subdivide the second copy if
internal. The requests are disjoint and symmetric. Consequently the
new meshes meet exactly at the old shared vertices and their shared
open edges, and no original adjacency disappears from their union.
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


/-- Ordered conflicts on which the first occurrence can be changed. -/
def early (P : J → V → V → Prop) (Q : K → V → V → Prop) :=
  {p : V × V | Side P p.1 p.2 ∧ Side Q p.1 p.2 ∧ ¬Exposed P p.1 p.2}

/-- Ordered conflicts requiring a change in the second mesh. -/
def late (P : J → V → V → Prop) (Q : K → V → V → Prop) :=
  {p : V × V | Exposed P p.1 p.2 ∧ Side Q p.1 p.2 ∧ ¬Exposed Q p.1 p.2}

/-- The two transformed pieces use only their own subdivision vertices. -/
structure Resolved (S T : Set V) (P : J → V → V → Prop) (Q : K → V → V → Prop)
    (d e : ℕ) (U W₀ : Set (Reserve V)) (B : J → Reserve V → Reserve V → Prop)
    (C : K → Reserve V → Reserve V → Prop) : Prop where
  left : Reserved S P d (early P Q) U B
  right : Reserved T Q e (late P Q) W₀ C

namespace Resolved
variable {U W₀ : Set (Reserve V)}
  {B : J → Reserve V → Reserve V → Prop} {C : K → Reserve V → Reserve V → Prop}
  (R : Resolved S T P Q d e U W₀ B C)

theorem resolve [Finite V] (M : Mesh S P d) (N : Mesh T Q e) :
    ∃ U W₀ B C, Resolved S T P Q d e U W₀ B C := by
  obtain ⟨U,B,h⟩ := Reserved.all M (early P Q) (fun _ e => e.2.2)
  obtain ⟨W₀,C,k⟩ := Reserved.all N (late P Q) (fun _ e => e.2.2)
  exact ⟨U,W₀,B,C,h,k⟩

include R

theorem inter : U ∩ W₀ = original '' (S ∩ T) := by
  ext p
  constructor
  · rintro ⟨u,v⟩
    cases p with
    | inl x => exact ⟨x,⟨(R.left.members x).mp u,(R.right.members x).mp v⟩,rfl⟩
    | inr p => exact ((R.left.names _ u).2.2 (R.right.names _ v).1).elim
  rintro ⟨x,⟨u,v⟩,rfl⟩
  exact ⟨(R.left.members x).mpr u,(R.right.members x).mpr v⟩

theorem shared :
    Side B (original x) (original y) ∧ Side C (original x) (original y) ↔
      Exposed P x y ∧ Exposed Q x y := by
  rw [R.left.sides,R.right.sides]
  constructor
  · rintro ⟨⟨p,a⟩,q,b⟩
    have old : Exposed P x y := by_contra fun h => a (.inl ⟨p,q,h⟩)
    exact ⟨old,by_contra fun h => b (.inl ⟨old,q,h⟩)⟩
  rintro ⟨p,q⟩
  have pp := (R.left.original_border x y).mpr p
  have qq := (R.right.original_border x y).mpr q
  exact ⟨(R.left.sides _ _).mp pp.side,(R.right.sides _ _).mp qq.side⟩

theorem kept (M : Mesh S P d) (N : Mesh T Q e) : Side (glue B C) (original x) (original y) ↔ Side P x y ∨ Side Q x y := by
  rw [Joint.side,R.left.sides,R.right.sides]
  constructor
  · exact fun m => m.imp And.left And.left
  intro h
  -- A lost first copy forces a retained second copy, in both orientations.
  by_cases sel : Selected (early P Q) x y
  · have e : Side Q x y ∧ ¬Exposed P x y := by
      rcases sel with s|s
      · exact s.2
      exact ⟨N.reverse s.2.1,fun g => s.2.2 (M.border g)⟩
    refine .inr ⟨e.1,?_⟩
    rintro (q|q)
    · exact e.2 q.1
    exact e.2 (M.border q.1)
  by_cases p : Side P x y
  · exact .inl ⟨p,sel⟩
  refine .inr ⟨h.resolve_left p,?_⟩
  rintro (m|m)
  · exact p m.1.side
  exact p (M.reverse m.1.side)

#print axioms early
#print axioms late
#print axioms Resolved
#print axioms resolve
#print axioms inter
#print axioms shared
#print axioms kept

end Resolved
end GNRS.Depth
