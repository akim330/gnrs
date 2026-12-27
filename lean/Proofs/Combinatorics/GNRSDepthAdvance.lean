import Proofs.Combinatorics.GNRSDepthTransport

/-!
# Following one open society through consecutive surgeries

An intermediate society may meet the surface on two cycles.
There is no requirement that these two cycles already lie in
different components of the residual graph. A second strip can
join the cycles before the result is assigned to one new cell.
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

/-- The active perimeter vertices of a surface. -/
def exposed (R : Set (List V)) := {x | ∃ L ∈ R, x ∈ L}

theorem exposed_one : exposed {L} = nodes L := by ext; simp [exposed]

theorem exposed_two : exposed {L,M} = nodes L ∪ nodes M := by
  ext
  simp [exposed,or_and_right,exists_or]

/-- The society occupies the active holes R and avoids all passive
perimeters H. It may have vertices away from the surface. -/
structure Window (S K : Set V) (R H : Set (List V)) : Prop where
  meet : S ∩ K = exposed R
  off : ∀ x y, Rim H x y → x ∉ K

theorem Window.rim (h : Window S K R H) : exposed R ⊆ K :=
  fun _ m => (h.meet.superset m).2

theorem Window.inter (h : Window S K R H) (sub : T ⊆ K) :
    S ∩ T = T ∩ exposed R := by
  rw [← h.meet,Set.inter_left_comm,Set.inter_eq_self_of_subset_left sub]

/-- One or more surgeries, before distributing the survivors into
new cells. K and C are the old and new societies. Y is the set of
vertices paid for as extra apices. -/
structure Advance (A : Surface S R d) (K : Set V) (G : SimpleGraph V)
    (B : Surface T R' e) (C Y : Set V) (F : SimpleGraph V) : Prop where
  old : S ⊆ T
  support : T ⊆ S ∪ K
  sub : C ⊆ K
  paid : Y ⊆ K
  cover : K ⊆ T ∪ C ∪ Y
  kept : ∀ x y, A.Edge x y → B.Edge x y
  edges : ∀ x ∈ K \ Y, ∀ y ∈ K \ Y, G.Adj x y →
    B.Edge x y ∨ x ∈ C ∧ y ∈ C ∧ F.Adj x y

namespace Advance
variable {A : Surface S R d} {B : Surface T R' e} {J : Surface S' R'' g}

theorem trans (h : Advance A K G B C Y F) (u : Advance B C F J E Z P) :
    Advance A K G J E (Y ∪ Z) P := by
  refine ⟨h.old.trans u.old,?_,u.sub.trans h.sub,Set.union_subset h.paid (u.paid.trans h.sub),
    ?_,fun x y m => u.kept x y (h.kept x y m),?_⟩
  · exact u.support.trans (Set.union_subset h.support (h.sub.trans Set.subset_union_right))
  · intro x hx
    rcases h.cover hx with (m|m)|m
    · exact .inl (.inl (u.old m))
    · exact (u.cover m).imp_right Or.inr
    exact .inr (.inl m)
  intro x hx y hy e
  rcases h.edges x ⟨hx.1,fun m => hx.2 (.inl m)⟩ y ⟨hy.1,fun m => hy.2 (.inl m)⟩ e
      with m|⟨a,b,h⟩
  · exact .inl (u.kept _ _ m)
  exact u.edges x ⟨a,fun m => hx.2 (.inr m)⟩ y ⟨b,fun m => hy.2 (.inr m)⟩ h

theorem same (A : Surface S R d) (K : Set V) (G : SimpleGraph V) :
    Advance A K G A K ∅ G :=
  ⟨Set.Subset.rfl,Set.subset_union_left,Set.Subset.rfl,Set.empty_subset _,
    fun _ m => .inl (.inr m),fun _ _ h => h,
    fun _ x _ y e => .inr ⟨x.1,y.1,e⟩⟩

theorem reindex (h : Advance A K G B C Y F)
    {U U' : Set (List V)} (inEq : R = U) (outEq : R' = U') :
    Advance (A.reindex inEq) K G (B.reindex outEq) C Y F :=
  ⟨h.old,h.support,h.sub,h.paid,h.cover,h.kept,h.edges⟩

theorem enlarge (h : Advance A K G B C Y F) : S ∪ (T ∩ K) = T := by
  ext x
  constructor
  · exact fun m => m.elim (fun t => h.old t) And.left
  exact fun m => (h.support m).imp_right (fun z => ⟨m,z⟩)

end Advance

#print axioms exposed
#print axioms exposed_one
#print axioms exposed_two
#print axioms Window
#print axioms Window.rim
#print axioms Window.inter
#print axioms Advance
#print axioms Advance.trans
#print axioms Advance.same
#print axioms Advance.reindex
#print axioms Advance.enlarge

end Surface
end GNRS.Depth
