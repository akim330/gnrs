import Proofs.Combinatorics.GNRSTilesRotation
import Mathlib.Tactic.FinCases

/-!
# Five branch sets of a forbidden crossing

A cross supplies all pairwise contacts between four disjoint
parts of the boundary. A single pole adjacent to all four parts
provides the final branch.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Depth Depth.Strip

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y : List V} {a b c d x y e f : V}
  {S T : Set V} {F : Set (List V)}
variable {A B C D E P Q R : Set V}

/-- The pair of conditions on two different branches. -/
structure Joint (G : SimpleGraph V) (A B : Set V) : Prop where
  disjoint : Disjoint A B
  touch : Disc.Touch G A B

theorem Joint.symm (h : Joint G A B) : Joint G B A := ⟨h.disjoint.symm,h.touch.symm⟩

/-- Six contacts among four branches and one pole force K₅. -/
theorem five (excluded : Trace.TwoExcluded G)
    (ca : (G.induce A).Connected) (cb : (G.induce B).Connected)
    (cc : (G.induce C).Connected) (cd : (G.induce D).Connected)
    (ab : Joint G A B) (ac : Joint G A C) (ad : Joint G A D)
    (bc : Joint G B C) (bd : Joint G B D) (cd' : Joint G C D)
    (ae : Joint G A {e}) (be : Joint G B {e}) (ce : Joint G C {e}) (de : Joint G D {e}) :
    False := by
  let v : Fin 5 → Set V := ![A,B,C,D,{e}]
  have ce' := Disc.point G e
  have conn (i) : (G.induce (v i)).Connected := by
    fin_cases i <;> first | exact ca | exact cb | exact cc | exact cd | exact ce'
  have upper (i j) (h : i < j) : Joint G (v i) (v j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact ab | exact ac | exact ad | exact ae | exact bc | exact bd | exact be |
        exact cd' | exact ce | exact de | exact absurd h (by decide)
  have all (i j) (ne : i ≠ j) : Joint G (v i) (v j) :=
    (lt_or_gt_of_ne ne).elim (upper _ _) (fun h => (upper _ _ h).symm)
  exact excluded.1 ⟨v,conn,fun i j ne => (all i j ne).disjoint,
    fun i j h => (all i j h.ne).touch⟩

/-- A branch lying away from the pole can touch it at any
of its named boundary vertices. -/
theorem pole (off : e ∉ A) (ha : a ∈ A) (adj : G.Adj e a) : Joint G A {e} :=
  ⟨by simpa using off, a,ha,e,rfl,adj.symm⟩

/-- Attach the interior of a link to its first vertex. The new
branch adds only vertices from the given reserve outside the rim. -/
theorem grow (link : Link G (P \ R) a c) (ha : a ∈ P) (base : a ∈ A)
    (ca : (G.induce A).Connected) :
    ∃ B, (G.induce B).Connected ∧ A ⊆ B ∧ B ⊆ A ∪ (P \ R) ∧ ∃ y ∈ B, G.Adj c y := by
  obtain ⟨T,sub,conn,ta,y,hy,adj⟩ := link.symm.leg
    (P := R \ {a}) Set.sdiff_subset ha (by simp)
  refine ⟨A ∪ T,?_,Set.subset_union_left,?_,y,.inr hy,adj⟩
  · apply Disc.Via.gather (show a ∈ A ∪ T from .inl base)
    rintro z (hz|hz)
    · exact Disc.Via.along ca Set.subset_union_left base hz
    exact Disc.Via.along conn Set.subset_union_right ta hz
  rintro z (hz|hz)
  · exact .inl hz
  by_cases eq : z = a
  · exact .inl (eq.symm ▸ base)
  exact .inr ⟨(sub hz).1,fun h => (sub hz).2 ⟨h,eq⟩⟩

/-- A new branch avoids all unassigned rim vertices. -/
theorem avoids (sub : P ⊆ A ∪ (B \ R)) (rim : C ⊆ R)
    (sep : Disjoint A C) : Disjoint P C := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (sub hx).elim (fun h => Set.disjoint_left.mp sep h hy) (fun h => h.2 (rim hy))

#print axioms Joint
#print axioms Joint.symm
#print axioms five
#print axioms pole
#print axioms grow
#print axioms avoids

end GNRS.Tiles
