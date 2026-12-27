module

public import Proofs.Combinatorics.GNRSFlatJumps

/-!
# Pairing jumps in a reserve

The two far ends are joined in a part of the mesh away from the
working rectangle. No other jump of the selection can touch this
connector, since a jump has no internal marked vertex and every far
end lies on its own connector.
-/

@[expose] public section

namespace GNRS.Flat.Mesh
open SimpleGraph Disc

variable {V α : Type*} {G : SimpleGraph V} {w h p a b q : ℕ} {M : Mesh G w h}
  {J : Jumps M p a b α} {S : Finset α} {U : Set V}

/-- Indices of two consecutive members of the sorted selection. -/
def evenSlot (i : Fin q) : Fin (2*q) := ⟨2*i.val,by omega⟩
def oddSlot (i : Fin q) : Fin (2*q) := ⟨2*i.val+1,by omega⟩

theorem in_pair (i : Fin q) : evenSlot i < oddSlot i := Nat.lt_succ_self _

theorem between_pairs {i j : Fin q} (lt : i < j) : oddSlot i < evenSlot j := by
  change 2*i.val+1 < 2*j.val
  omega

/-- Consecutive pairs of a subsequence can be connected by mutually
disjoint sets in U. -/
structure Links (J : Jumps M p a b α) (S : Finset α) (U : Set V) (q : ℕ) where
  f : Fin (2*q) → α
  mem : ∀ i, f i ∈ S
  inc : StrictMono (J.x ∘ f)
  D : Fin q → Set V
  sub : ∀ i, D i ⊆ U
  conn : ∀ i, (G.induce (D i)).Connected
  left : ∀ i, J.tail (f (evenSlot i)) ∈ D i
  right : ∀ i, J.tail (f (oddSlot i)) ∈ D i
  dis : ∀ i j, i ≠ j → Disjoint (D i) (D j)

namespace Links

variable (L : Links J S U q)

/-- Concatenate the two approaches and their connector. -/
def both (i : Fin q) := J.path (L.f (evenSlot i)) ∪ L.D i ∪ J.path (L.f (oddSlot i))

theorem joined (i : Fin q) : (G.induce (L.both i)).Connected := by
  have join := induce_union_connected (J.conn _).preconnected (L.conn i).preconnected
    ⟨_,J.last _,L.left i⟩
  exact induce_union_connected join.preconnected (J.conn _).preconnected
    ⟨_,.inr (L.right i),J.last _⟩

variable (F : Frame w h p) (inside : ∀ i ∈ S, F.l ≤ J.x i ∧ J.x i ≤ F.r ∧
    F.t < J.y i ∧ J.y i < F.b)
  (marked : U ⊆ M.marks) (away : Disjoint U (M.rect F.l F.r (F.t-2*p) (F.b+2*p)))

include inside away in
private theorem misses (i : Fin (2*q)) : J.head (L.f i) ∉ U := by
  obtain ⟨lx,xr,ty,yb⟩ := inside _ (L.mem i)
  exact fun hu => Set.disjoint_left.mp away hu
    (M.sub_rect lx xr (by omega) (by omega) (J.start _))

include inside marked away in
private theorem apart {i j : Fin q} (ne : i ≠ j) {k : Fin (2*q)}
    (hk : J.tail (L.f k) ∈ L.D i) : Disjoint (J.path (L.f k)) (L.D j) := by
  apply Set.disjoint_left.mpr
  intro z hz h
  rcases J.pure _ _ hz (marked (L.sub _ h)) with rfl | rfl
  · exact L.misses F inside away _ (L.sub _ h)
  exact Set.disjoint_left.mp (L.dis _ _ ne) hk h

include inside marked away in
theorem free (i j : Fin q) (lt : i < j) : Disjoint (L.both i) (L.both j) := by
  have pp (k m : Fin (2*q)) (lt : k < m) : Disjoint (J.path (L.f k)) (J.path (L.f m)) :=
    J.dis _ _ (fun e => (L.inc lt).ne (congrArg J.x e))
  have s := between_pairs lt
  have t := in_pair i
  have u := in_pair j
  have x := L.apart F inside marked away lt.ne (L.left i)
  have y := L.apart F inside marked away lt.ne (L.right i)
  have z := (L.apart F inside marked away lt.ne' (L.left j)).symm
  have w := (L.apart F inside marked away lt.ne' (L.right j)).symm
  simp only [both,Set.disjoint_union_left,Set.disjoint_union_right]
  exact ⟨⟨⟨⟨pp _ _ (t.trans s),z⟩,pp _ _ s⟩,
    ⟨⟨x,L.dis _ _ lt.ne⟩,y⟩⟩,⟨⟨pp _ _ (t.trans (s.trans u)),w⟩,pp _ _ (s.trans u)⟩⟩


include away in
private theorem seen (i : Fin (2*q)) {z x y}
    (path : z ∈ J.path (L.f i)) (cell : z ∈ M.cell x y) (lx : F.l ≤ x) (xr : x ≤ F.r)
    (ty : F.t-2*p ≤ y) (yb : y ≤ F.b+2*p) (tail : J.tail (L.f i) ∈ U) :
    x = J.x (L.f i) ∧ y = J.y (L.f i) := by
  have xw := lt_of_le_of_lt xr F.width
  have yh := lt_of_le_of_lt yb F.height
  rcases J.pure _ _ path (M.marked xw yh cell) with rfl | rfl
  · obtain ⟨u,v,_⟩ := J.valid (L.f i)
    exact M.unique xw yh u v cell (J.start _)
  exact (Set.disjoint_left.mp away tail (M.sub_rect lx xr ty yb cell)).elim

/-- Join two original jumps into a single jump crossing a gap. -/
def skip (i : Fin q) : Skip M F where
  l := J.x (L.f (evenSlot i))
  r := J.x (L.f (oddSlot i))
  y := J.y (L.f (evenSlot i))
  z := J.y (L.f (oddSlot i))
  span := by
    have lt : J.x (L.f (evenSlot i)) < J.x (L.f (oddSlot i)) := L.inc (in_pair i)
    have := J.spacing _ _ (show L.f (evenSlot i) ≠ L.f (oddSlot i) from
      fun e => lt.ne (congrArg J.x e))
    exact ⟨(inside _ (L.mem _)).1,by omega,(inside _ (L.mem _)).2.1⟩
  rows := ⟨(inside _ (L.mem _)).2.2.1,(inside _ (L.mem _)).2.2.2,(inside _ (L.mem _)).2.2⟩
  jump := L.both i
  conn := L.joined i
  first := ⟨_,J.start _,.inl (.inl (J.first _))⟩
  last := ⟨_,J.start _,.inr (J.first _)⟩
  clear z x y mem cell lx xr ty yb := by
    rcases mem with (path | mid) | path
    · exact .inl (L.seen F away _ path cell lx xr ty yb (L.sub _ (L.left i)))
    · exact (Set.disjoint_left.mp away (L.sub _ mid) (M.sub_rect lx xr ty yb cell)).elim
    exact .inr (L.seen F away _ path cell lx xr ty yb (L.sub _ (L.right i)))

include L inside marked away in
theorem clique (large : Bend.PairGrid.needed p ≤ q) :
    Problem.Minor (completeGraph (Fin p)) G := by
  refine Skip.clique (L.skip F inside away) (fun _ _ lt => L.inc (between_pairs lt)) ?_ large
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact L.free F inside marked away _ _ lt
  exact (L.free F inside marked away _ _ gt).symm

end Links
end GNRS.Flat.Mesh
