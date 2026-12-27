import Proofs.Combinatorics.GNRSFlatSwitch

/-!
# Using a long jump as a crossing

A jump joins columns l and r with an unused column between them.
Descend the first column, take the jump, and descend the last column.
The other arm follows column l+1 straight through the gap. On the upper
side use l and l+1 as the selected positions, and on the lower side use
l+1 and r. Thus the two connections are in the crossed order.
-/

namespace GNRS.Flat.Mesh
open SimpleGraph Disc

variable {V : Type*} {G : SimpleGraph V} {w h p q : ℕ} {M : Mesh G w h}
  {F : Frame w h p}

/-- The path may travel outside the working rectangle, where other
parts of the mesh can serve as reserves for joining two remote ends. -/
structure Skip (M : Mesh G w h) (F : Frame w h p) where
  l : ℕ
  r : ℕ
  y : ℕ
  z : ℕ
  span : F.l ≤ l ∧ l+2 ≤ r ∧ r ≤ F.r
  rows : F.t < y ∧ y < F.b ∧ F.t < z ∧ z < F.b
  jump : Set V
  conn : (G.induce jump).Connected
  first : (M.cell l y ∩ jump).Nonempty
  last : (M.cell r z ∩ jump).Nonempty
  clear : ∀ ⦃a x t⦄, a ∈ jump → a ∈ M.cell x t → F.l ≤ x → x ≤ F.r →
    F.t-2*p ≤ t → t ≤ F.b+2*p → (x = l ∧ t = y) ∨ (x = r ∧ t = z)

namespace Skip

variable (A : Skip M F)

/-- Include a vertical piece from the top and another from the bottom,
with the jump between. -/
def one := (M.rect A.l A.l (F.t+1) A.y ∪ A.jump) ∪ M.rect A.r A.r A.z (F.b-1)

/-- A complete column disjoint from the first arm. -/
def two := M.rect (A.l+1) (A.l+1) (F.t+1) (F.b-1)

/-- A bound on all the space used by this switch. -/
def support := M.rect A.l A.r (F.t+1) (F.b-1) ∪ A.jump

theorem width : A.r < w := lt_of_le_of_lt A.span.2.2 F.width

theorem full : A.one ∪ A.two ⊆ A.support := by
  have := A.span
  have := A.rows
  refine Set.union_subset (Set.union_subset (Set.union_subset ?_ Set.subset_union_right) ?_) ?_
  · exact (M.rect_mono le_rfl (by omega) le_rfl (by omega)).trans Set.subset_union_left
  · exact (M.rect_mono (by omega) le_rfl (by omega) le_rfl).trans Set.subset_union_left
  exact (M.rect_mono (by omega) (by omega) le_rfl le_rfl).trans Set.subset_union_left

private theorem conn1 : (G.induce A.one).Connected := by
  have := A.span
  have := A.rows
  have := F.height
  have := A.width
  have first := M.rect_conn (l := A.l) (r := A.l) (t := F.t+1) (b := A.y)
    le_rfl (by omega) (by omega) (by omega)
  have last := M.rect_conn (l := A.r) (r := A.r) (t := A.z) (b := F.b-1)
    le_rfl A.width (by omega) (by omega)
  obtain ⟨x,hx,u⟩ := A.first
  obtain ⟨y,hy,v⟩ := A.last
  have join := induce_union_connected first.preconnected A.conn.preconnected
    ⟨x,M.sub_rect le_rfl le_rfl (by omega) le_rfl hx,u⟩
  exact induce_union_connected join.preconnected last.preconnected
    ⟨y,.inr v,M.sub_rect le_rfl le_rfl le_rfl (by omega) hy⟩

private theorem apart : Disjoint A.one A.two := by
  have := A.width
  have := F.height
  have := A.span
  have := A.rows
  refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨?_,?_⟩,?_⟩
  · exact M.rect_dis (by omega) (by omega) (by omega) (by omega) (by omega)
  · apply Set.disjoint_left.mpr
    rintro a h ⟨x,y,l,r,t,b,k⟩
    have e := A.clear h k (by omega) (by omega) (by omega) (by omega)
    omega
  exact M.rect_dis (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The two horizontal rail bands are left untouched. -/
private theorem rails {t b : ℕ} (lo : F.t-2*p ≤ t) (hi : b ≤ F.b+2*p)
    (side : b ≤ F.t ∨ F.b ≤ t) : Disjoint (A.one ∪ A.two) (M.rect F.l F.r t b) := by
  have := A.rows
  have := F.height
  refine Disjoint.mono_left A.full (Set.disjoint_union_left.mpr ⟨?_,?_⟩)
  · exact M.rect_dis A.width (by omega) F.width (by omega) (by omega)
  apply Set.disjoint_left.mpr
  rintro a h ⟨x,y,l,r,t,b,k⟩
  have e := A.clear h k l r (by omega) (by omega)
  omega

/-- The jump realizes the slant from upper left to lower right.
Intersections of the jump with an unused part of the mesh pose no
restriction. -/
def switch : Switch M F := by
  have := A.span
  have := A.rows
  have := F.height
  have := A.width
  refine ⟨A.l,A.l+1,A.l+1,A.r,by omega,by omega,A.one,A.two,A.conn1,
    M.rect_conn le_rfl (by omega) (by omega) (by omega),A.apart,?_,?_,?_,?_,?_,?_⟩
  · exact (M.ver (by omega) (by omega)).mono (Set.Subset.refl _)
      ((M.sub_rect le_rfl le_rfl le_rfl (by omega)).trans
        (Set.subset_union_left.trans Set.subset_union_left))
  · exact (M.ver (by omega) (by omega)).mono (Set.Subset.refl _)
      (M.sub_rect le_rfl le_rfl le_rfl (by omega))
  · have edge := M.ver (x := A.l+1) (y := F.b-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ F.b)] at edge
    exact edge.mono (M.sub_rect le_rfl le_rfl (by omega) le_rfl) (Set.Subset.refl _)
  · have edge := M.ver (x := A.r) (y := F.b-1) A.width (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ F.b)] at edge
    exact edge.mono ((M.sub_rect le_rfl le_rfl (by omega) le_rfl).trans Set.subset_union_right)
      (Set.Subset.refl _)
  · exact A.rails le_rfl (by omega) (.inl le_rfl)
  exact A.rails (by omega) le_rfl (.inr le_rfl)

/-- Two separated intervals have disjoint supports when the original
jumps are disjoint. -/
theorem disjoint (B : Skip M F) (lr : A.r < B.l) (free : Disjoint A.jump B.jump) :
    Disjoint A.support B.support := by
  have := A.span
  have := B.span
  have := F.height
  refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,?_⟩,
    Set.disjoint_union_right.mpr ⟨?_,free⟩⟩
  · exact M.rect_dis A.width (by omega) B.width (by omega) (.inl lr)
  · apply Set.disjoint_left.mpr
    rintro a ⟨x,y,l,r,t,b,h⟩ k
    have := B.clear k h (by omega) (by omega) (by omega) (by omega)
    omega
  apply Set.disjoint_left.mpr
  rintro a k ⟨x,y,l,r,t,b,h⟩
  have := A.clear k h (by omega) (by omega) (by omega) (by omega)
  omega

/-- A sequence of disjoint local jumps, separated by columns,
suffices for the clique minor. -/
theorem clique (S : Fin q → Skip M F)
    (order : ∀ i j, i < j → (S i).r < (S j).l)
    (free : ∀ i j, i ≠ j → Disjoint (S i).jump (S j).jump)
    (large : Bend.PairGrid.needed p ≤ q) : Problem.Minor (completeGraph (Fin p)) G := by
  let R (i) := (S i).switch
  have above (i j) (ij : i < j) : (R i).b < (R j).a := by
    change (S i).l+1 < (S j).l
    have := order i j ij
    have := (S i).span
    omega
  have below (i j) (ij : i < j) : (R i).d < (R j).c :=
    lt_trans (order i j ij) (Nat.lt_succ_self _)
  have sorted (i j) (ij : i < j) : Disjoint (R i).region (R j).region :=
    ((S i).disjoint _ (order i j ij) (free i j ij.ne)).mono (S i).full (S j).full
  refine (Switch.assemble R above below ?_).clique large
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim (sorted i j) (fun ji => (sorted j i ji).symm)

#print axioms switch
#print axioms clique

end Skip
end GNRS.Flat.Mesh
