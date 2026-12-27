import Proofs.Combinatorics.GNRSDepthReorder

/-!
# Quantitative outcomes of the strip operations

Start at a rotated or reversed active order. A single surviving
hole suffices to return to a system at the old hole count, after
a twist or after a pair of strips forming a handle. Two surviving
holes of connectivity below k cost fewer than k additional apices
and increase the number of holes by one.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Structure Set
variable {G H F : SimpleGraph V} {U S Z B C D T : Set V}
  {a g p k q n : ℕ} {x y : V}
namespace Surface
variable {d m : ℕ} {L : Fin q → List V} {A : Surface S (Set.range L) d}
  {cell K : Fin q → Set V} {E : Fin q → SimpleGraph V} {i j : Fin q}

variable {M N : List V} {Y : Set V}

/-- A cell system with the stated parameters, prepared for a
further application of the excluded minor and compression lemmas. -/
def Stage (G : SimpleGraph V) (S Z : Set V) (d q n : ℕ) : Prop :=
  ∃ (L : Fin q → List V) (A : Surface S (Set.range L) d), ∃ cell E,
    System G Z A cell E ∧ Faithful G Z cell E ∧ NoBiclique G Z n

def atHole (A : Surface S (Set.range L) d) (i : Fin q) (o : Same (L i) M) :
    Surface S ({M} ∪ others L i) d :=
  (A.reindex ((others_eq L i).trans Set.singleton_union.symm)).reorder (o.one _)

namespace System
variable (h : Surface.System G Z A cell E) (ok : Faithful G Z cell E) (no : NoBiclique G Z n)
include h

theorem at_order (o : Same (L i) M) :
    Window S (cell i) {M} (others L i) ∧ M.Nodup :=
  ⟨(h.window i).one o,o.simple (h.orders.nd i)⟩

include ok no
variable [Finite V]

theorem resume {I : Set (List V)} {B' : Surface T (I ∪ others L i) m}
    {j : ℕ} {f : Fin j → List V} {block : Fin j → Set V}
    (step : Advance A (cell i) (E i) B' C Y F) (real : Narrow (E i) F C Y)
    (part : Assignment T C F f U block) (names : I = Set.range f) :
    Stage G T (Z ∪ (Y ∪ U)) m (q-1+j) n := by
  obtain ⟨D',sys,good,ex,_⟩ := h.rejoin ok step real part names no
  have now : Stage G T (Z ∪ (Y ∪ U)) m (q-({i} : Set (Fin q)).ncard+j) n :=
    ⟨_,D',_,_,sys,good,ex⟩
  simpa only [Set.ncard_singleton] using now

theorem one_hole {B' : Surface T ({M} ∪ others L i) m}
    (step : Advance A (cell i) (E i) B' C Y F) (real : Narrow (E i) F C Y)
    (w : Window T C {M} (others L i)) (nd : M.Nodup) (len : 3 ≤ M.length) :
    Stage G T (Z ∪ Y) m q n := by
  have result := h.resume ok no step real (Assignment.single F w nd len)
    (Assignment.range_one M).symm
  have qp := i.isLt
  rwa [Set.union_empty,show q-1+1 = q by omega] at result

theorem two_holes {B' : Surface T ({M,N} ∪ others L i) m}
    (step : Advance A (cell i) (E i) B' C Y F) (real : Narrow (E i) F C Y)
    (w : Window T C {M,N} (others L i)) (sep : Strip.Separate M N)
    (few : ¬ Grid.Linkage F (Disc.nodes M) (Disc.nodes N) k) :
    ∃ U : Set V, U.ncard < k ∧ Stage G T (Z ∪ Y ∪ U) m (q+1) n := by
  obtain ⟨U,block,lt,part⟩ := Assignment.low w sep few
  have result := h.resume ok no step real part (Assignment.range_two M N).symm
  have qp := i.isLt
  rw [← Set.union_assoc,show q-1+2 = q+1 by omega] at result
  exact ⟨U,lt,result⟩

#print axioms Stage
#print axioms atHole
#print axioms at_order
#print axioms resume
#print axioms one_hole
#print axioms two_holes

end System
end Surface
end GNRS.Depth
