import Proofs.Combinatorics.GNRSStripFlanks

/-!
# Restoring deleted vertices with no attachment to the window

All interiors removed by the local compression are in D. Thus
a restored vertex contributes no new attachment to any removed
component. It also has no edge to the strip in the torso: such
an edge would start in D, or be witnessed through D.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S D P Q A T R Z : Set V}
    {d : Corners V} {X Y : List V} {F : Set (List V)}
    {p w h k q a b : ℕ} {M : Belt G S p w h k} {m : Marks M R} {i : Fin q}
    {W : Blocks w q}

namespace Piece
variable (u : Piece G P D d A T X Y F)
include u

lemma deleted : P \ A ⊆ D :=
  fun _ h => by_contra fun out => h.2 (u.out ⟨h.1,out⟩)

omit u in
lemma same (sub : P ⊆ Q) : Q \ (A ∪ (Q \ P)) = P \ A := by
  ext x
  constructor
  · rintro ⟨m,t⟩
    exact ⟨by_contra fun h => t (.inr ⟨m,h⟩),fun h => t (.inl h)⟩
  exact fun h => ⟨sub h.1,fun v => v.elim h.2 (fun a => a.2 h.1)⟩

variable (sub : P ⊆ Q) (off : ∀ x ∈ Q \ P, ∀ y ∈ D, ¬ G.Adj x y)
include sub off

lemma restore_small [Finite V] : Small G Q (A ∪ (Q \ P)) := by
  intro L a c
  rw [same sub] at a
  have less : ports G (A ∪ (Q \ P)) L ⊆ ports G A L := by
    rintro x ⟨h,y,m,e⟩
    exact ⟨h.resolve_right fun q => off x q y (u.deleted (a m)) e,y,m,e⟩
  exact (Set.ncard_le_ncard less).trans (u.small L a c)

theorem restore [Finite V] : Piece G Q D d (A ∪ (Q \ P)) T X Y F := by
  refine ⟨?_,u.rim.trans subset_union_left,union_subset (u.inside.trans sub) sdiff_subset,
    u.restore_small sub off,u.within,?_⟩
  · intro x h
    by_cases m : x ∈ P
    · exact .inl (u.out ⟨m,h.2⟩)
    exact .inr ⟨h.1,m⟩
  rw [same sub]
  refine { u.disk with sub := u.disk.sub.trans subset_union_left,exit := ?_ }
  rintro x m y ⟨v,n⟩ adj
  rcases v with t|t
  · exact u.disk.exit _ m _ ⟨t,n⟩ adj
  exfalso
  rcases adj.2 with e|⟨B,b,r⟩
  · exact off _ t _ (u.within m) e.symm
  obtain ⟨z,zs,e⟩ := r.right
  exact off _ t _ (u.deleted (b zs)) e

#print axioms deleted
#print axioms same
#print axioms restore_small
#print axioms restore
end Piece

namespace Belt

open scoped Classical

/-- Retain only the vertices touching the actual local area. -/
def pay (M : Belt G S p w h k) (W : Blocks w q) (Z : Finset V) (i : Fin q) :=
  Z.filter (M.sees W Z i)

variable {Z : Finset V}

lemma paid (M : Belt G S p w h k) (W : Blocks w q) (Z : Finset V) (i : Fin q) :
    M.pay W Z i ⊆ Z := Finset.filter_subset _ _

lemma saved (M : Belt G S p w h k) (W : Blocks w q) (Z : Finset V) (i : Fin q) :
    S \ (Z : Set V) ⊆ S \ (M.pay W Z i : Set V) :=
  fun _ h => ⟨h.1,fun t => h.2 (M.paid W Z i t)⟩

lemma no_return (M : Belt G S p w h k) (W : Blocks w q) (Z : Finset V) (i : Fin q)
    (x : V) (h : x ∈ (S \ (M.pay W Z i : Set V)) \ (S \ (Z : Set V))) :
    ∀ y ∈ M.area W i Z, ¬ G.Adj x y := by
  intro y m e
  have z : x ∈ Z := by_contra fun v => h.2 ⟨h.1.1,v⟩
  exact h.1.2 (Finset.mem_filter.mpr ⟨z,h.1.1,y,m,e⟩)

#print axioms pay
#print axioms paid
#print axioms saved
#print axioms no_return
end Belt
end GNRS.Strip
