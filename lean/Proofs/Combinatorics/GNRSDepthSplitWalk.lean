import Proofs.Combinatorics.GNRSDepthSplit

/-!
# Following an edge across a subdivision

The new neighbors of each old vertex are exactly the images of
its old neighbors under redirection. Every chain can be followed,
replacing each split edge by two steps. This applies to the whole
mesh and separately to the boundary of each face.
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

namespace Split
variable {R : V → V → Prop}


variable (rev : ∀ ⦃a b⦄, R a b → R b a)
include rev

theorem step (h : R u v) : Split R x y z u (redirect x y z u v) := by
  unfold redirect
  split
  next e =>
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr ⟨h,.inl (.inl ⟨rfl,rfl⟩)⟩
    exact .inr ⟨rev h,.inr (.inl ⟨rfl,rfl⟩)⟩
  next e => exact .inl ⟨h,e⟩

theorem old (uz : u ≠ z) (h : Split R x y z u v) :
    ∃ w, R u w ∧ redirect x y z u w = v := by
  rcases h with ⟨h,k⟩ | ⟨h,k|k⟩
  · exact ⟨v,h,ite_eq_right k⟩
  · rcases k with ⟨rfl,rfl⟩ | ⟨_,e⟩
    · exact ⟨y,h,ite_eq_left (Or.inl ⟨rfl,rfl⟩ : Ends x y x y)⟩
    exact (uz e.symm).elim
  rcases k with ⟨rfl,rfl⟩ | ⟨_,e⟩
  · exact ⟨x,rev h,ite_eq_left (Or.inr ⟨rfl,rfl⟩ : Ends x y y x)⟩
  exact (uz e.symm).elim

theorem path (h : R u v) : EqvGen (Split R x y z) u v := by
  by_cases e : Ends x y u v
  · have a := step (x := x) (y := y) (z := z) rev h
    have b := step (x := x) (y := y) (z := z) rev (rev h)
    rw [redirect,ite_eq_left e] at a
    rw [redirect,ite_eq_left e.symm] at b
    exact .trans _ _ _ (.rel _ _ a) (.symm _ _ (.rel _ _ b))
  exact .rel _ _ (.inl ⟨h,e⟩)

theorem chain (h : EqvGen R u v) : EqvGen (Split R x y z) u v := by
  induction h with
  | rel _ _ e => exact path rev e
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

/-- A side of the subdivided polygon is connected to a vertex
of a side of the old polygon. -/
theorem attach (h : Split R x y z u v) :
    ∃ a b, R a b ∧ EqvGen (Split R x y z) u a := by
  by_cases eq : u = z
  · subst u
    rcases h with ⟨e,_⟩ | ⟨e,_⟩
    · exact ⟨_,_,e,.refl _⟩
    exact ⟨_,_,e,.rel _ _ (.inr ⟨e,.inl (.inr ⟨rfl,rfl⟩)⟩)⟩
  obtain ⟨w,e,_⟩ := old rev eq h
  exact ⟨_,_,e,.refl _⟩

theorem connected (join : ∀ ⦃a b c d⦄, R a b → R c d → EqvGen R a c)
    (h : Split R x y z u v) {w : V} (k : Split R x y z t w) :
    EqvGen (Split R x y z) u t := by
  obtain ⟨_,_,a,p⟩ := attach rev h
  obtain ⟨_,_,b,q⟩ := attach rev k
  exact .trans _ _ _ p (.trans _ _ _ (chain rev (join a b)) (.symm _ _ q))

#print axioms step
#print axioms old
#print axioms path
#print axioms chain
#print axioms attach
#print axioms connected

end Split
end GNRS.Depth
