module

public import Proofs.Combinatorics.GNRSCylinderSeams

/-!
# Two prescribed columns define a cut

The endpoints on each rim specify the two complementary arcs.
The internal vertices of the actual radial paths are off both
rims, and stay in the corresponding column intervals.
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
include u o v in
theorem cuts (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) (ne : i ≠ j) :
    ∃ A B X Y M N,
      (l.sheet conn).Cuts (h.sheet conn)
        (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B X Y M N ∧
      nodes (Depth.segment (U.start a i) M (U.stop (b-1) i)) ⊆ U.privatePath a b i ∧
      nodes (Depth.segment (U.start a j) N (U.stop (b-1) j)) ⊆ U.privatePath a b j := by
  have top (k) := (U.wheel a).sub k (U.first a (by omega) k)
  have low (k) := U.stop_rim (a := b) (by omega) bd k
  have diff : U.start a i ≠ U.start a j := fun e =>
    Set.disjoint_left.mp ((U.wheel a).apart i j ne) (U.first a (by omega) i)
      (e.symm ▸ U.first a (by omega) j)
  obtain ⟨A,B,r⟩ := Sheet.ends (top i) (top j) diff
  obtain ⟨X,Y,s⟩ := Sheet.ends (low i) (low j) (fun e => ne (U.inj (by omega) bd e))
  obtain ⟨M,m,bm,mm⟩ := U.radial ab bd i
  obtain ⟨N,n,bn,mn⟩ := U.radial ab bd j
  have loc (k) :
      U.column a b k \ nodes (U.wheel a).rim ⊆ K \
        (nodes (U.wheel a).rim ∪ nodes (U.wheel b).rim) := by
    intro x m
    exact ⟨(contained u ha bd k m.1).1,fun g =>
      Set.disjoint_left.mp (U.column_rim bd k) m.1 (g.resolve_left m.2)⟩
  obtain ⟨back,front⟩ := o.beyond u v ha ab bd
  exact ⟨A,B,X,Y,M,N,⟨r,s,back,front,
    Sheet.radial_of_line m (top i) (low i) (mm.trans (loc i)) back front,
    Sheet.radial_of_line n (top j) (low j) (mn.trans (loc j)) back front,
    (U.columns bd ne).mono (mm.trans Set.sdiff_subset) (mn.trans Set.sdiff_subset)⟩,bm,bn⟩

end Oriented
end GNRS.Flat
