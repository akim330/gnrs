import Proofs.Combinatorics.GNRSDepthRejoin

/-!
# Choosing the starting point and orientation of a port order

The unoriented mesh is insensitive to cyclic rotations and
reversals. During strip surgery these choices can be made anew
for each active hole, independently of all passive ones.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc
variable {S T S' K C E Y Z : Set V}
  {R R' R'' H : Set (List V)} {D : Set (List V)}
  {G F P : SimpleGraph V} {d e g n k : ℕ} {L M : List V} {x y : V}
namespace Surface

open List
variable {I J P₁ Q : List V}

/-- Same cyclic order, allowing either orientation. -/
def Same (L M : List V) : Prop := L ~r M ∨ L.reverse ~r M

namespace Same

theorem refl (L : List V) : Same L L := .inl (.refl _)

theorem symm (h : Same L M) : Same M L :=
  h.imp IsRotated.symm (fun e => List.isRotated_reverse_comm_iff.mpr e.symm)

theorem trans (h : Same L M) (u : Same M J) : Same L J := by
  rcases h with a|a <;> rcases u with b|b
  · exact .inl (a.trans b)
  · exact .inr (a.reverse.trans b)
  · exact .inr (a.trans b)
  exact .inl ((List.isRotated_reverse_comm_iff.mp a).trans b)

theorem vertices (h : Same L M) : nodes L = nodes M := by
  rcases h with m|m
  · exact rotated_nodes m
  rw [← rotated_nodes m]
  ext
  simp

theorem size (h : Same L M) : L.length = M.length := by
  rcases h with ⟨n,rfl⟩|⟨n,rfl⟩ <;> simp

theorem simple (h : Same L M) (nd : L.Nodup) : M.Nodup :=
  h.elim (fun m => m.nodup_iff.mp nd)
    (fun m => m.nodup_iff.mp (List.nodup_reverse.mpr nd))

theorem side (h : Same L M) (e : Border L x y) : Border M x y := by
  rcases h with m|m
  · exact e.imp (fun k => k.rotate m) (fun k => k.rotate m)
  exact e.symm.imp (fun k => k.reverse.rotate m) (fun k => k.reverse.rotate m)

theorem one (h : Same L M) (H : Set (List V)) :
    ∀ x y, Rim ({L} ∪ H) x y ↔ Rim ({M} ∪ H) x y := by
  intro x y
  rw [Strip.rim_union,Strip.rim_union,rim_one,rim_one]
  exact or_congr ⟨h.side,h.symm.side⟩ Iff.rfl

theorem two (h : Same L M) (u : Same I J) (H : Set (List V)) :
    ∀ x y, Rim ({L,I} ∪ H) x y ↔ Rim ({M,J} ∪ H) x y := by
  intro x y
  rw [Strip.rim_union,Strip.rim_union,rim_insert,rim_insert,rim_one,rim_one]
  exact or_congr (or_congr ⟨h.side,h.symm.side⟩ ⟨u.side,u.symm.side⟩) Iff.rfl

theorem separate (h : Same L M) (u : Same I J) (s : Strip.Separate L I) :
    Strip.Separate M J :=
  ⟨h.simple s.first,u.simple s.second,s.long.trans_eq h.size,s.tall.trans_eq u.size,
    by rw [← h.vertices,← u.vertices]; exact s.apart⟩

end Same

def reorder (A : Surface S R d) (same : ∀ x y, Rim R x y ↔ Rim R' x y) :
    Surface S R' d where
  W := A.W
  finite := A.finite
  I := A.I
  label := A.label
  injective := A.injective
  base := A.base
  sides := A.sides
  mesh := A.mesh
  exact := A.exact
  border := by intro x y; simp only [A.border,same]

theorem Window.one (w : Window S K {L} H) (same : Same L M) :
    Window S K {M} H :=
  ⟨by rw [w.meet,exposed_one,exposed_one,same.vertices],w.off⟩

theorem Window.two (w : Window S K {L,I} H) (h : Same L M) (u : Same I J) :
    Window S K {M,J} H :=
  ⟨by rw [w.meet,exposed_two,exposed_two,h.vertices,u.vertices],w.off⟩

theorem Advance.change {A : Surface S R d} {B : Surface T R' e}
    {A' : Surface S H d} {B' : Surface T R'' e}
    (h : Advance A K G B C Y F)
    (first : ∀ x y, A'.Edge x y → A.Edge x y)
    (last : ∀ x y, B.Edge x y → B'.Edge x y) :
    Advance A' K G B' C Y F :=
  ⟨h.old,h.support,h.sub,h.paid,h.cover,
    fun x y m => last x y (h.kept _ _ (first x y m)),
    fun x hx y hy e => (h.edges x hx y hy e).imp_left (last x y)⟩

#print axioms Same
#print axioms Same.refl
#print axioms Same.symm
#print axioms Same.trans
#print axioms Same.vertices
#print axioms Same.size
#print axioms Same.simple
#print axioms Same.side
#print axioms Same.one
#print axioms Same.two
#print axioms Same.separate
#print axioms reorder
#print axioms Window.one
#print axioms Window.two
#print axioms Advance.change

end Surface
end GNRS.Depth
