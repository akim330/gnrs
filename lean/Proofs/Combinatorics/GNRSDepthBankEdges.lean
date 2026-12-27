import Proofs.Combinatorics.GNRSDepthAlternating

/-!
# Boundary accounting for a strip

The common sides are exactly those on the sewing paths. The
remaining old and inserted sides partition the new boundary.
All other holes stay unchanged.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc List
variable {L M N A B C D U O : List V} {x y a b c r : V}

variable {P Q X Y : List V} {R R' H F : Set (List V)} {S T : Set V}
  {G : SimpleGraph V} {d : ℕ}

namespace Strip
variable {E J K : V → V → Prop}

structure Separate (L M : List V) : Prop where
  first : L.Nodup
  second : M.Nodup
  long : 3 ≤ L.length
  tall : 3 ≤ M.length
  apart : Disjoint (nodes L) (nodes M)

theorem double (h : Separate (two a U b M) (two c O r N)) :
    Alternates {two a U b M,two c O r N}
      (pair (segment a U b) (segment c O r))
      (pair (segment b M a) (segment r N c)) := by
  have u := cycle h.first h.long
  have v := cycle h.second h.tall
  constructor
  · intro x y
    rw [rim_insert,← rim_one,u.sides,v.sides,pair,pair]
    tauto
  rintro x y (e|e) (f|f)
  · exact u.apart e f
  · exact Set.disjoint_left.mp h.apart
      (Border.left (rim_one.mp ((u.sides x y).mpr (.inl e))))
      (Border.left (rim_one.mp ((v.sides x y).mpr (.inr f))))
  · exact Set.disjoint_left.mp h.apart
      (Border.left (rim_one.mp ((u.sides x y).mpr (.inr f))))
      (Border.left (rim_one.mp ((v.sides x y).mpr (.inl e))))
  exact v.apart e f

theorem rim_union : Rim (R ∪ H) x y ↔ Rim R x y ∨ Rim H x y := by
  simp only [Rim,Set.mem_union,or_and_right,exists_or]

/-- The three complementary descriptions of a surgery. -/
structure Exchange (R R' : Set (List V)) (L : List V) (E J K : V → V → Prop) : Prop where
  old : Alternates R E J
  patch : Alternates {L} E K
  new : Alternates R' J K

namespace Exchange
variable (h : Exchange R R' L E J K) (other : ∀ x y, Rim H x y → x ∉ T)
    (inside : nodes L ⊆ T)
include h

theorem shared : Rim R x y ∧ Border L x y ↔ E x y := by
  rw [← rim_one,h.old.sides,h.patch.sides]
  constructor
  · rintro ⟨e|e,m|m⟩
    · exact e
    · exact e
    · exact m
    exact (h.new.apart e m).elim
  exact fun e => ⟨.inl e,.inl e⟩

theorem change_iff : Rim R' x y ↔
    (Rim R x y ∧ ¬Border L x y) ∨ (Border L x y ∧ ¬Rim R x y) := by
  rw [← rim_one,h.old.sides,h.patch.sides,h.new.sides]
  have ej : ¬(E x y ∧ J x y) := fun a => h.old.apart a.1 a.2
  have ek : ¬(E x y ∧ K x y) := fun a => h.patch.apart a.1 a.2
  have jk : ¬(J x y ∧ K x y) := fun a => h.new.apart a.1 a.2
  tauto

include other inside

theorem full : Rim (R ∪ H) x y ∧ Border L x y ↔ E x y := by
  rw [rim_union,← h.shared]
  exact ⟨fun e => ⟨e.1.resolve_right (fun m => other _ _ m (inside e.2.left)),e.2⟩,
    fun e => ⟨.inl e.1,e.2⟩⟩

theorem update (x y : V) : Rim (R' ∪ H) x y ↔
    (Rim (R ∪ H) x y ∧ ¬Border L x y) ∨ (Border L x y ∧ ¬Rim (R ∪ H) x y) := by
  rw [rim_union,rim_union,h.change_iff]
  by_cases m : Rim H x y
  · have neg : ¬Border L x y := fun e => other _ _ m (inside e.left)
    simp [neg,m]
  simp [m]

#print axioms Separate
#print axioms double
#print axioms rim_union
#print axioms Exchange
#print axioms shared
#print axioms change_iff
#print axioms full
#print axioms update

end Exchange
end Strip
end GNRS.Depth
