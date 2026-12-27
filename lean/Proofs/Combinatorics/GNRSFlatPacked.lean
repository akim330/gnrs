import Proofs.Combinatorics.GNRSFlatRemote

/-!
# A large packing of long jumps forces a clique

Use a working rectangle with the jumps starting strictly between
its rail bands. The far ends above it, below it, or past a common
column cut can be paired in a reserve rectangle. Otherwise there
are enough jumps with mutually disjoint column projections to use
them directly in a taller working rectangle.
-/

namespace GNRS.Flat.Mesh
open SimpleGraph

variable {V α ι : Type*} {G : SimpleGraph V} {w h p a b q : ℕ} {M : Mesh G w h}

namespace Jumps

variable (J : Jumps M p a b α) {S : Finset α}

private theorem remote_pos (q : ℕ) : 0 < remoteCost q := Nat.succ_pos _

private theorem need_pos {q} (need : Bend.PairGrid.needed p ≤ q) : 0 < q := by
  unfold Bend.PairGrid.needed at need
  omega

/-- Pair on the other side of a row or column cut. -/
private theorem remote (need : Bend.PairGrid.needed p ≤ q)
    (large : remoteCost q ≤ S.card) {l r L R T D : ℕ} (rw : r < w) (Rw : R < w)
    (Dh : D < h) (apart : r < L ∨ R < l ∨ b+2*p+1 < T ∨ D+2*p+1 < a)
    (whereabouts : ∀ i ∈ S, l ≤ J.x i ∧ J.x i ≤ r ∧ L ≤ J.u i ∧ J.u i ≤ R ∧
      T ≤ J.v i ∧ J.v i ≤ D) : Problem.Minor (completeGraph (Fin p)) G := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (remote_pos _) large)
  have := J.height i
  have := J.room_top
  have := J.room_bot
  let F : Frame w h p := ⟨l,r,a-1,b+1,rw,by omega,by omega,by omega⟩
  obtain ⟨links⟩ := J.reserve Rw Dh (fun i hi => (whereabouts i hi).2.2)
    (need_pos need) large
  refine links.clique F ?_ (M.rect_marks Rw Dh) ?_ need
  · intro i hi
    have := J.height i
    obtain ⟨x,y,_⟩ := whereabouts i hi
    exact ⟨x,y,by dsimp [F]; omega,by dsimp [F]; omega⟩
  exact M.rect_dis Rw Dh F.width F.height (by dsimp [F]; omega)

/-- At a common column only one starting point can lie on that
column. Enough others must start strictly on the same side. -/
private theorem straddle (need : Bend.PairGrid.needed p ≤ q)
    (large : 2*remoteCost q+1 ≤ S.card) (z : ℕ)
    (common : ∀ i ∈ S, min (J.x i) (J.u i) ≤ z ∧ z ≤ max (J.x i) (J.u i)) :
    Problem.Minor (completeGraph (Fin p)) G := by
  let A := S.filter (fun i => J.x i < z)
  let B := S.filter (fun i => ¬ J.x i < z)
  let C := B.filter (fun i => z < J.x i)
  let E := B.filter (fun i => ¬ z < J.x i)
  have count : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
  have split : C.card + E.card = B.card := Finset.card_filter_add_card_filter_not _
  have tiny : E.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    simp only [E,B,Finset.mem_filter] at hi hj
    exact J.x_inj (by omega)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have zw : z < w := by have := common i hi; have := J.valid i; omega
  have good := J.valid i
  by_cases enough : remoteCost q ≤ A.card
  · apply J.remote need enough (l := 0) (r := z-1) (L := z) (R := w-1) (T := 0)
      (D := h-1) (by omega) (by omega) (by omega) _ _
    · obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (remote_pos _) enough)
      have : J.x j < z := (Finset.mem_filter.mp hj).2
      omega
    intro j hj
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hj
    have := common j mem
    have := J.valid j
    omega
  apply J.remote need (S := C) (by omega) (l := z+1) (r := w-1) (L := 0) (R := z)
    (T := 0) (D := h-1) (by omega) zw (by omega) (by omega)
  intro j hj
  simp only [C,B,Finset.mem_filter] at hj
  have := common j hj.1.1
  have := J.valid j
  omega

/-- For jumps whose second end is not remote in its row coordinate,
the buffer bound makes the interval-packing alternative usable. -/
private theorem near (need : Bend.PairGrid.needed p ≤ q)
    (large : q*(2*remoteCost q+1) ≤ S.card)
    (band : ∀ i ∈ S, a ≤ J.v i+2*p+1 ∧ J.v i ≤ b+2*p+1) :
    Problem.Minor (completeGraph (Fin p)) G := by
  let L i := min (J.x i) (J.u i)
  let R i := max (J.x i) (J.u i)
  rcases pack_intervals L R S (Nat.succ_pos _) (fun _ _ =>
    (min_le_left _ _).trans (le_max_left _ _)) large with
    ⟨f,mem,sep⟩ | ⟨z,U,_,many,common⟩
  · let i : Fin q := ⟨0,need_pos need⟩
    have := J.valid (f i)
    have := J.height (f i)
    have := J.room_top
    have := J.room_bot
    let F : Frame w h p :=
      ⟨0,w-1,a-(2*p+2),b+2*p+2,by omega,by omega,by omega,by omega⟩
    let A (i : Fin q) : Skip M F := J.direct F (f i)
      (by have := J.valid (f i); dsimp [F]; omega)
      (by have := J.height (f i); have := band _ (mem i); dsimp [F]; omega)
      (J.buffer _ (band _ (mem i)).1 (band _ (mem i)).2)
    refine Skip.clique A sep ?_ need
    intro i j ne
    apply J.dis
    intro same
    rcases lt_or_gt_of_ne ne with lt | gt
    · have := sep i j lt
      rw [same] at this
      unfold L R at this
      omega
    have := sep j i gt
    rw [same] at this
    unfold L R at this
    omega
  exact J.straddle need many z common

include J in
/-- First separate the jumps whose far ends lie above or below the
working rectangle. -/
theorem clique [Fintype α] (need : Bend.PairGrid.needed p ≤ q)
    (large : 2*remoteCost q + q*(2*remoteCost q+1) ≤ Fintype.card α) :
    Problem.Minor (completeGraph (Fin p)) G := by
  let S := Finset.univ (α := α)
  let A := S.filter (fun i => J.v i+2*p+1 < a)
  let B := S.filter (fun i => ¬ J.v i+2*p+1 < a)
  let C := B.filter (fun i => b+2*p+1 < J.v i)
  let D := B.filter (fun i => ¬ b+2*p+1 < J.v i)
  have count : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
  have split : C.card + D.card = B.card := Finset.card_filter_add_card_filter_not _
  have card : S.card = Fintype.card α := Finset.card_univ
  have := remote_pos q
  obtain ⟨i,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have := J.valid i
  have := J.height i
  have := J.room_top
  have := J.room_bot
  by_cases top : remoteCost q ≤ A.card
  · apply J.remote need top (l := 0) (r := w-1) (L := 0) (R := w-1) (T := 0)
      (D := a-(2*p+2)) (by omega) (by omega) (by omega) (by omega)
    intro j hj
    have : J.v j+2*p+1 < a := (Finset.mem_filter.mp hj).2
    have := J.valid j
    omega
  by_cases bot : remoteCost q ≤ C.card
  · apply J.remote need bot (l := 0) (r := w-1) (L := 0) (R := w-1)
      (T := b+2*p+2) (D := h-1) (by omega) (by omega) (by omega) (by omega)
    intro j hj
    have : b+2*p+1 < J.v j := (Finset.mem_filter.mp hj).2
    have := J.valid j
    omega
  apply J.near need (S := D) (by omega)
  intro j hj
  simp only [D,B,Finset.mem_filter] at hj
  omega

end Jumps

/-- A packing of jumpCost p jumps from distinct aligned buffers
forces a clique minor of order p. -/
theorem Aligned.clique {W : Windows M.marks ι} (A : M.Aligned W p a b)
    {P : Finset (W.Arc G)} (pack : Windows.Packed P) (large : jumpCost p ≤ P.card) :
    Problem.Minor (completeGraph (Fin p)) G := by
  obtain ⟨J⟩ := A.jumps pack
  apply J.clique le_rfl
  rw [Fintype.card_coe]
  exact large

#print axioms Jumps.clique
#print axioms Aligned.clique

end GNRS.Flat.Mesh
