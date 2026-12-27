module

public import Proofs.Combinatorics.GNRSCylinderDirection
public import Proofs.Combinatorics.GNRSChannelRingSeparated

/-!
# An active channel inside an annular interval

Use every row except the terminal one as an active channel.
One final connection to the omitted wheel certifies which side
of the last active row contains the far boundary.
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

namespace Channel.Available
variable {U : Channel P n d} {q : ℕ} (e : U.Available H a (q+1))

omit [Fintype V] in
include e in
theorem shorter : U.Available H a q :=
  ⟨by have := e.depth; omega,fun r ar rb => e.cycle r ar (by omega),
    fun r ar rb => e.line r ar (by omega)⟩

omit [Fintype V] in
theorem crossing (sub : U.band a (q+1) ⊆ S) :
    Tiles.Crossing e.shorter.channel S (nodes (U.wheel a).rim)
      (nodes (U.wheel (a+(q+1))).rim) := by
  have bd := e.depth
  let j : Fin n := ⟨0,by have := (U.wheel a).count; omega⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [e.shorter.channel_band (by omega),Nat.add_zero]
    rintro x (⟨r,l,h,m⟩|⟨r,l,h,i,m⟩)
    · exact sub (.inl ⟨r,l,by omega,m⟩)
    exact sub (.inr ⟨r,l,by omega,i,m⟩)
  · intro i hi iq
    rw [e.shorter.channel_rim iq,Set.disjoint_union_right]
    exact ⟨U.apart _ (by omega) _ (by omega) (by omega),
      U.apart _ (by omega) _ bd (by omega)⟩
  · intro i iq k
    rw [Set.disjoint_union_right]
    exact ⟨U.clear (a+i) (by omega) _ _ (by omega),U.clear _ (by omega) _ _ bd⟩
  · rw [e.shorter.channel_rim (by omega),Nat.add_zero]
    have h := (U.wheel a).sub j ((U.wheel a).line j).start
    exact ⟨_,h,h⟩
  have p := e.line (a+q) (by omega) (by omega) j
  have first := (U.wheel _).sub j (U.first (a+q) (by omega) j)
  have last := (U.wheel _).sub j (U.last (a+q) (by omega) j)
  refine ⟨_,?_,p.conn,?_,?_,?_⟩
  · intro z m
    simp [Depth.segment] at m
    rcases m with rfl|rfl|m
    · exact sub (.inl ⟨a+q,by omega,by omega,first⟩)
    · exact sub (.inl ⟨a+q+1,by omega,by omega,last⟩)
    exact sub (.inr ⟨a+q,by omega,by omega,j,m⟩)
  · rw [e.shorter.channel_rim le_rfl]
    exact ⟨_,p.start,first⟩
  · rw [← Nat.add_assoc]
    exact ⟨_,last,p.finish⟩
  intro i iq
  rw [e.shorter.channel_rim iq.le]
  apply Set.disjoint_left.mpr
  intro z m t
  simp [Depth.segment] at m
  rcases m with rfl|rfl|m
  · exact Set.disjoint_left.mp (U.apart (a+q) (by omega) (a+i) (by omega) (by omega)) first t
  · exact Set.disjoint_left.mp (U.apart (a+q+1) (by omega) (a+i) (by omega) (by omega)) last t
  exact Set.disjoint_left.mp (U.clear (a+q) (by omega) j (a+i) (by omega)) m t

end Channel.Available
end GNRS.Flat
