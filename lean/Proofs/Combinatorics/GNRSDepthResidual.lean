import Proofs.Combinatorics.GNRSDepthAdvance

/-!
# The graph left behind an inserted disk

Keep all vertices outside the disk and the vertices on the new
rim. Edges internal to the inserted part become surface edges.
Every other surviving edge remains a genuine graph edge on the
residual vertices. Paid vertices on the rim are isolated there.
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

/-- Keep the untouched interior and the full new boundary. -/
def survivors (K T : Set V) (R : Set (List V)) := (K \ T) ∪ exposed R

/-- Retain exactly the genuine nonexceptional edges on the residual
vertex set. -/
def residual (G : SimpleGraph V) (K T Y : Set V) (R : Set (List V)) :=
  Steiner.internal G (survivors K T R \ Y)

/-- The unused old rim vertices all remain on the new rim. New
rim vertices are either old rim vertices or in the added disk. -/
structure Margin (K T : Set V) (R R' : Set (List V)) : Prop where
  sub : T ⊆ K
  stay : exposed R \ T ⊆ exposed R'
  next : exposed R' ⊆ exposed R ∪ T

namespace Margin
variable (h : Window S K R H) (m : Margin K T R R')
include h m

theorem inside : exposed R' ⊆ K := m.next.trans (Set.union_subset h.rim m.sub)

theorem sub_res : survivors K T R' ⊆ K :=
  Set.union_subset Set.sdiff_subset (m.inside h)

theorem window : Window (S ∪ T) (survivors K T R') R' H := by
  refine ⟨?_,fun x y e a => h.off x y e (m.sub_res h a)⟩
  ext x
  constructor
  · rintro ⟨v,m'|u⟩
    · exact m.stay ⟨h.meet.subset ⟨v.resolve_right m'.2,m'.1⟩,m'.2⟩
    exact u
  exact fun u => ⟨(m.next u).imp_left (fun a => (h.meet.superset a).1),.inr u⟩

end Margin

/-- Local graph conditions on the strip after any apex deletions.
The part in T has an embedding, and only the visible flanks may
still have neighbors off T. -/
structure BanksFit (K T Y W : Set V) (G P : SimpleGraph V) : Prop where
  paid : Y ⊆ K
  edges : ∀ x ∈ T \ Y, ∀ y ∈ T \ Y, G.Adj x y → P.Adj x y
  exit : ∀ x ∈ T \ Y, ∀ y ∈ (K \ T) \ Y, G.Adj x y → x ∈ W

namespace BanksFit
variable {W : Set V} {A : Surface S D d} {B : Surface (S ∪ T) R'' e}
  (fit : BanksFit K T Y W G P)
include fit

theorem retain (visible : W ⊆ exposed R') (u : x ∈ K \ Y) (v : y ∈ K \ Y)
    (e : G.Adj x y) (openSide : ¬ (x ∈ T ∧ y ∈ T)) :
    x ∈ survivors K T R' := by
  by_cases inside : x ∈ T
  · exact .inr (visible (fit.exit x ⟨inside,u.2⟩ y
      ⟨⟨v.1,fun z => openSide ⟨inside,z⟩⟩,v.2⟩ e))
  exact .inl ⟨u.1,inside⟩

theorem advance {I : Set (List V)}
    (win : Window S K R H) (m : Margin K T R R') (visible : W ⊆ exposed R')
    (patch : Disc.Patch P T L I)
    (sides : ∀ x y, B.Edge x y ↔ A.Edge x y ∨ Side (polygons I) x y) :
    Advance A K G B (survivors K T R') Y (residual G K T Y R') := by
  refine ⟨Set.subset_union_left,Set.union_subset_union Set.Subset.rfl m.sub,
    m.sub_res win,fit.paid,?_,fun x y e => (sides x y).mpr (.inl e),?_⟩
  · intro x hx
    by_cases a : x ∈ T
    · exact .inl (.inl (.inr a))
    exact .inl (.inr (.inl ⟨hx,a⟩))
  intro x u y v adj
  by_cases inside : x ∈ T ∧ y ∈ T
  · have e := fit.edges x ⟨inside.1,u.2⟩ y ⟨inside.2,v.2⟩ adj
    exact .inl ((sides _ _).mpr (.inr (Polygons.actual patch inside.1 inside.2 e)))
  have rx := fit.retain visible u v adj inside
  have ry := fit.retain visible v u adj.symm (fun h => inside h.symm)
  exact .inr ⟨rx,ry,adj,⟨rx,u.2⟩,⟨ry,v.2⟩⟩

end BanksFit

#print axioms survivors
#print axioms residual
#print axioms Margin
#print axioms Margin.inside
#print axioms Margin.sub_res
#print axioms Margin.window
#print axioms BanksFit
#print axioms BanksFit.retain
#print axioms BanksFit.advance

end Surface
end GNRS.Depth
