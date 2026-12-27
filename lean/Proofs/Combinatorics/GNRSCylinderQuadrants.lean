module

public import Proofs.Combinatorics.GNRSRoundFourMeeting
public import Proofs.Combinatorics.GNRSChannelRingSpan
public import Proofs.Combinatorics.GNRSCylinderDirection

/-!
# The sector decomposition on four selected columns

Choose a common rotation of the block indices on the two wheels.
The annulus is cut using a single choice of path in each column.
In particular the strips between consecutive cuts have the same
path lists along their shared sides.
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


open Depth.Strip List

namespace Wheel
variable {z₀ l : Fin n} {a₀ b₀ c₀ d₀ : V}

omit [Fintype V] in
theorem marked_four (W : Wheel P n) (ij : offset z₀ i < offset z₀ j)
    (jk : offset z₀ j < offset z₀ k) (kl : offset z₀ k < offset z₀ l)
    (m : a₀ ∈ W.block i) (t : b₀ ∈ W.block j)
    (r : c₀ ∈ W.block k) (s : d₀ ∈ W.block l) :
    ∃ A B C D, W.rim ~r four a₀ A b₀ B c₀ C d₀ D := by
  have ne : i ≠ l := fun e => (ij.trans (jk.trans kl)).ne (congrArg (offset z₀) e)
  have diff : a₀ ≠ d₀ := fun e => Set.disjoint_left.mp (W.apart i l ne) m (e.symm ▸ s)
  obtain ⟨L,R,f⟩ := Sheet.ends (W.sub i m) (W.sub l s) diff
  obtain ⟨A,T,e⟩ := List.append_of_mem (mem_nodes.mp
    (W.between_inner z₀ ij (jk.trans kl) m s f t))
  have g : W.rim ~r two b₀ T d₀ (R ++ a₀ :: A) := by
    refine f.trans ?_
    simpa [two,e] using (List.isRotated_append (l := a₀ :: A) (l' := b₀ :: (T ++ d₀ :: R)))
  obtain ⟨B,C,u⟩ := List.append_of_mem (mem_nodes.mp (W.between_inner z₀ jk kl t s g r))
  exact ⟨A,B,C,R,by rw [e,u] at f; simpa [two,four] using f⟩

end Wheel
namespace Oriented
open Channel
variable {U : Channel P n d} {b q : ℕ}
  {h : Halo G Z K R D₀ (U.wheel b).rim}
  (u : Nest G Z K R D₀ U) (o : Oriented U b h)
variable {l : Halo G Z K R D₀ (U.wheel a).rim}
  (v : Oriented U a l)
variable (conn : Tiles.Biconnected P K)

include u v o in
/-- Select the four seams before choosing either of the
strip rectangles. The complementary pair supply the fans. -/
theorem quadrants (ha : 2 ≤ a) (ab : a < b) (bd : b < d)
    {z₀ t : Fin n} (ij : offset z₀ i < offset z₀ j)
    (jk : offset z₀ j < offset z₀ k) (kt : offset z₀ k < offset z₀ t) :
    ∃ A B C D X Y I J W Q R₀ T,
      (l.sheet conn).Sectors (h.sheet conn)
        (U.start a i) (U.start a j) (U.start a k) (U.start a t)
        (U.stop (b-1) i) (U.stop (b-1) j) (U.stop (b-1) k) (U.stop (b-1) t)
        A B C D X Y I J W Q R₀ T ∧
      nodes (Depth.segment (U.start a i) W (U.stop (b-1) i)) ⊆ U.privatePath a b i ∧
      nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j)) ⊆ U.privatePath a b j ∧
      nodes (Depth.segment (U.start a k) R₀ (U.stop (b-1) k)) ⊆ U.privatePath a b k ∧
      nodes (Depth.segment (U.start a t) T (U.stop (b-1) t)) ⊆ U.privatePath a b t := by
  obtain ⟨A,B,C,D,top⟩ := (U.wheel a).marked_four ij jk kt (U.first a (by omega) i)
    (U.first a (by omega) j) (U.first a (by omega) k) (U.first a (by omega) t)
  have low (v) := U.stop_block (a := b) (by omega) bd.le v
  obtain ⟨X,Y,I,J,bot⟩ := (U.wheel b).marked_four ij jk kt (low i) (low j) (low k) (low t)
  have ne {u v} (e : offset z₀ u < offset z₀ v) := show u ≠ v from
    fun h => e.ne (congrArg (offset z₀) h)
  obtain ⟨_,_,_,_,W,Q,f,w,q⟩ := o.cuts u v conn (by omega) ab bd.le (ne ij)
  obtain ⟨_,_,_,_,R₀,T,g,m,r⟩ := o.cuts u v conn (by omega) ab bd.le (ne kt)
  have sub {x y : V} {M : List V} : nodes M ⊆ nodes (Depth.segment x M y) :=
    fun _ i => by simp [Depth.segment,mem_nodes.mp i]
  have dis {i j} (e : offset z₀ i < offset z₀ j) :=
    U.private_dis (a := a) (by omega) bd.le (ne e)
  refine ⟨A,B,C,D,X,Y,I,J,W,Q,R₀,T,?_,w,q,m,r⟩
  exact ⟨top,bot,f.back,f.front,o.direction u v conn ha ab bd,f.left,f.right,g.left,g.right,
    f.apart,(dis jk).mono (sub.trans q) (sub.trans m),g.apart,
    (dis (ij.trans (jk.trans kt))).symm.mono (sub.trans r) (sub.trans w),
    (dis (ij.trans jk)).mono (sub.trans w) (sub.trans m),
    (dis (jk.trans kt)).mono (sub.trans q) (sub.trans r)⟩

end Oriented
end GNRS.Flat
