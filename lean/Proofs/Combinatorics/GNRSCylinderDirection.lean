import Proofs.Combinatorics.GNRSCylinderSpare

/-!
# Consistent orientation throughout a protected nest

The signs agree for every eligible pair of depths. In particular,
all choices of radial cuts give complementary sectors, even when
the two prescribed cuts leave no spare column on the other arc.
-/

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

include u o v conn

theorem direction (ha : 2 ≤ a) (ab : a < b) (bd : b < d) :
    (h.sheet conn).sign = (l.sheet conn).sign := by
  have n4 := (U.wheel a).count
  let z : Fin n := ⟨0,by omega⟩
  let i := spin z 0
  let j := spin z 1
  let k := spin z 2
  have ij : offset z i < offset z j := by
    unfold i j offset
    rw [spin_clock z (by omega),spin_clock z (by omega)]
    omega
  have jk : offset z j < offset z k := by
    unfold j k offset
    rw [spin_clock z (by omega),spin_clock z (by omega)]
    omega
  have ne : i ≠ j := fun e => ij.ne (congrArg (offset z) e)
  obtain ⟨A,B,X,Y,M,N,r,lm,rn⟩ := o.cuts u v conn (by omega) ab bd.le ne
  have avoid := misses conn r (by omega) ab bd ij jk lm rn
  let x := (U.wheel (a-1)).start k
  let y := U.stop ((b+1)-1) k
  have mx : x ∈ nodes (U.wheel (a-1)).rim :=
    (U.wheel _).sub k ((U.wheel _).line k).start
  have my : y ∈ nodes (U.wheel (b+1)).rim := U.stop_rim (by omega) bd k
  apply (l.sheet conn).direction (h.sheet conn) r.sheet r.flip.sheet r.loop_eq
    (u := x) (x := y)
  · refine Via.along (U.private_conn (a := a-1) (b := b+1) (by omega) bd k)
      (fun t mt => ⟨?_,Set.disjoint_left.mp avoid mt⟩)
      (.inr ⟨a-1,le_rfl,by omega,.inl ((U.wheel _).line k).start⟩) (.inl rfl)
    rcases mt with rfl|mt
    · exact (u.near _ (by omega) bd my).1
    exact (contained u (by omega) bd k mt).1
  · exact l.free (v.before _ (by omega)) mx
  · exact h.free (o.before _ (by omega)) mx
  · exact ⟨v.behind u (by omega) (by omega) bd my,(v.after _ (by omega) bd y my).1⟩
  exact ⟨o.behind u (by omega) (by omega) bd my,(o.after _ (by omega) bd y my).1⟩

/-- Use the synchronized sign for an arbitrary prescribed pair.
There is no restriction on the number of intervening columns. -/
theorem sectors (ha : 2 ≤ a) (ab : a < b) (bd : b < d) (ne : i ≠ j) :
    ∃ A B X Y M N,
      ∃ r₀ : (l.sheet conn).Cuts (h.sheet conn)
        (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B X Y M N,
      (l.sheet conn).Split (h.sheet conn) r₀.sheet r₀.flip.sheet ∧
      nodes (Depth.segment (U.start a i) M (U.stop (b-1) i)) ⊆ U.privatePath a b i ∧
      nodes (Depth.segment (U.start a j) N (U.stop (b-1) j)) ⊆ U.privatePath a b j := by
  obtain ⟨A,B,X,Y,M,N,r₀,lm,rn⟩ := o.cuts u v conn (by omega) ab bd.le ne
  refine ⟨A,B,X,Y,M,N,r₀,?_,lm,rn⟩
  have diff : U.start a i ≠ U.stop (b-1) i :=
    fun e => Set.disjoint_left.mp r₀.sep r₀.top (e.symm ▸ r₀.bottom)
  obtain ⟨y,s⟩ := Step.out r₀.left.line.start r₀.left.line.last diff
  exact fun _ _ m _ _ => (l.sheet conn).annular_sum (h.sheet conn) r₀.sheet
    r₀.flip.sheet r₀.loop_eq rfl rfl (o.direction u v conn ha ab bd)
    ((l.sheet conn).inside r₀.top) (r₀.seam_step s) m _

#print axioms direction
#print axioms sectors

end Oriented
end GNRS.Flat
