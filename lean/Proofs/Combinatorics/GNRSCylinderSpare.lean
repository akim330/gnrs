module

public import Proofs.Combinatorics.GNRSCylinderCuts

/-!
# Reading the order of two wheels on the same side

Only one pair of cuts needs a spare column. Use columns 0 and 1
in a reading of the wheel, and use column 2 as a path missing the
short sector. Its end one row earlier and its end one row later
force the two signs to agree. This fixes all other cuts as well.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

namespace Oriented
open Channel
variable {U : Channel P n d} {b q : ℕ}
  {h : Halo G Z K R D₀ (U.wheel b).rim}
  (u : Nest G Z K R D₀ U) (o : Oriented U b h)
variable {l : Halo G Z K R D₀ (U.wheel a).rim}
  (v : Oriented U a l)
variable (conn : Tiles.Biconnected P K)

open Depth.Strip

variable {A B X Y M N : List V}
  (r₀ : (l.sheet conn).Cuts (h.sheet conn)
    (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B X Y M N)

include r₀ in
lemma misses {z : Fin n} (ha : 1 ≤ a) (ab : a < b) (bd : b < d)
    (ij : offset z i < offset z j) (jk : offset z j < offset z k)
    (lm : nodes (Depth.segment (U.start a i) M (U.stop (b-1) i)) ⊆ U.privatePath a b i)
    (rn : nodes (Depth.segment (U.start a j) N (U.stop (b-1) j)) ⊆ U.privatePath a b j) :
    Disjoint (U.privatePath (a-1) (b+1) k)
      (nodes (four (U.start a i) A (U.start a j) N (U.stop (b-1) j)
        X.reverse (U.stop (b-1) i) M.reverse)) := by
  have avoid {p : Fin n} (le : offset z p ≤ offset z j) :
      Disjoint (U.privatePath (a-1) (b+1) k) (U.column (a-1) (b+1) p) := by
    have ne : k ≠ p := fun e => jk.not_ge (e.symm ▸ le)
    exact (U.private_dis (by omega) bd ne).mono_right (Set.subset_insert _ _)
  have extend (p : Fin n) : U.privatePath a b p ⊆ U.column (a-1) (b+1) p :=
    U.private_extend (by omega) ab.le (by omega) (by omega) bd.le p
  rw [Sheet.Cuts.nodes_quad]
  apply Set.disjoint_left.mpr
  rintro x hx ((f|f)|f|f)
  · obtain ⟨p,_,le,q⟩ := (U.wheel a).between_outer z ij
      (U.first _ (by omega) _) (U.first _ (by omega) _) r₀.outer f
    exact Set.disjoint_left.mp (avoid le) hx ⟨a,by omega,by omega,.inl q⟩
  · obtain ⟨p,_,le,q⟩ := (U.wheel b).between_outer z ij
      (U.stop_block (by omega) bd.le _) (U.stop_block (by omega) bd.le _) r₀.inner f
    exact Set.disjoint_left.mp (avoid le) hx ⟨b,by omega,by omega,.inl q⟩
  · exact Set.disjoint_left.mp (avoid ij.le) hx (extend _ (lm (by simp [Depth.segment,mem_nodes.mp f])))
  exact Set.disjoint_left.mp (avoid le_rfl) hx (extend _ (rn (by simp [Depth.segment,mem_nodes.mp f])))

end Oriented
end GNRS.Flat
