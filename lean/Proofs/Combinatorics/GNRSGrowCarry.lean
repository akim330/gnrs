import Proofs.Combinatorics.GNRSGrowRelabel

/-!
# Relabelling rows, crosses and surface patterns

A row read from the cut o becomes a row read from v whenever τ rides
from o to v. Crosscaps, handles, nested crosses and sequences of surface
patterns consist of rows, so they are carried over too. The `_at`
versions keep track of the cut. In the others the cut of the pattern is
unrelated to the one from which τ rides, and `Rides.recut` supplies a
suitable new one.
-/

namespace GNRS.Bend

variable {n n' k q t : ℕ} {F : Family n} {τ : Fin n → Fin n'} {u o : Fin n} {v : Fin n'}

theorem Row.marked_x (A : Row F o k) (i : Fin k) : Marked F (A.x i) :=
  ⟨_,A.chord i,by simp⟩

theorem Row.marked_y (A : Row F o k) (i : Fin k) : Marked F (A.y i) :=
  ⟨_,A.chord i,by simp⟩

/-- A row uses only its own chords. -/
def Row.own (A : Row F o k) : Row A.family o k :=
  ⟨A.x,A.y,fun i => A.mem_family.mpr ⟨i,rfl⟩,A.first,A.apart⟩

/-- Relabel a row, keeping its indices. -/
def Row.relabel (A : Row F o k) (h : Rides F τ o v) : Row (relabel τ F) v k where
  x := τ ∘ A.x
  y := τ ∘ A.y
  chord i := relabel_pair (A.chord i)
  first _ _ ij := h _ _ (A.marked_x _) (A.marked_x _) (A.first ij)
  apart i j := h _ _ (A.marked_x i) (A.marked_y j) (A.apart i j)

theorem Row.relabel_down (A : Row F o k) (h : Rides F τ o v) (down : A.Down) :
    (A.relabel h).Down :=
  fun _ _ ij => h _ _ (A.marked_y _) (A.marked_y _) (down ij)

theorem Row.relabel_up (A : Row F o k) (h : Rides F τ o v) (up : A.Up) :
    (A.relabel h).Up :=
  fun _ _ ij => h _ _ (A.marked_y _) (A.marked_y _) (up ij)

theorem Row.relabel_family (A : Row F o k) (h : Rides F τ o v) :
    (A.relabel h).family = Bend.relabel τ A.family := by
  unfold Row.family Bend.relabel
  rw [Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp [Row.relabel,Finset.image_insert]

/-- Relabel a list of crossing pairs. -/
def CrossPairs.relabel (A : CrossPairs F o q) (h : Rides F τ o v) :
    CrossPairs (relabel τ F) v q where
  a := τ ∘ A.a
  b := τ ∘ A.b
  c := τ ∘ A.c
  d := τ ∘ A.d
  ac i := relabel_pair (A.ac i)
  bd i := relabel_pair (A.bd i)
  ab i := h _ _ (A.left.marked_x i) (A.right.marked_x i) (A.ab i)
  cd i := h _ _ (A.left.marked_y i) (A.right.marked_y i) (A.cd i)
  gap _ _ ij := h _ _ (A.right.marked_x _) (A.left.marked_x _) (A.gap ij)
  banks i j := h _ _ (A.right.marked_x i) (A.left.marked_y j) (A.banks i j)

namespace Rides

theorem crosscap (h : Rides F τ u v) (cap : Crosscap F k) : Crosscap (relabel τ F) k := by
  obtain ⟨o,A,up⟩ := cap
  obtain ⟨w,hw⟩ := h.recut o
  exact ⟨w,A.relabel hw,A.relabel_up hw up⟩

theorem handle (h : Rides F τ u v) (hd : Handle F k) : Handle (relabel τ F) k := by
  obtain ⟨o,A,B,da,db,xx,xy,yy⟩ := hd
  obtain ⟨w,hw⟩ := h.recut o
  exact ⟨w,A.relabel hw,B.relabel hw,A.relabel_down hw da,B.relabel_down hw db,
    fun i j => hw _ _ (A.marked_x i) (B.marked_x j) (xx i j),
    fun i j => hw _ _ (B.marked_x i) (A.marked_y j) (xy i j),
    fun i j => hw _ _ (A.marked_y i) (B.marked_y j) (yy i j)⟩

/-- Nested crosses read from the cut o are read from v afterwards,
when τ rides from o to v. -/
theorem nested_at (h : Rides F τ o v) (A : CrossPairs F o q)
    (nest : ∀ i j, i < j → clock o (A.d j) < clock o (A.c i)) :
    ∀ i j, i < j → clock v ((A.relabel h).d j) < clock v ((A.relabel h).c i) :=
  fun i j ij => h _ _ (A.right.marked_y j) (A.left.marked_y i) (nest i j ij)

theorem nested (h : Rides F τ u v) (hn : Nested F q) : Nested (relabel τ F) q := by
  obtain ⟨o,A,nest⟩ := hn
  obtain ⟨w,hw⟩ := h.recut o
  exact ⟨w,A.relabel hw,hw.nested_at A nest⟩

/-- A sequence of surface patterns read from o is read from v
afterwards. The individual patterns keep their own cuts. -/
theorem successive_at (h : Rides F τ o v) (hs : Nonempty (Successive F o t k)) :
    Nonempty (Successive (relabel τ F) v t k) := by
  obtain ⟨S⟩ := hs
  refine ⟨⟨fun i => relabel τ (S.part i),fun i => Finset.image_subset_image (S.sub i),?_,?_⟩⟩
  · exact fun i => (S.thick i).imp (h.mono (S.sub i)).crosscap (h.mono (S.sub i)).handle
  intro i j ij x y hx' hy'
  obtain ⟨x,hx,rfl⟩ := marked_relabel.mp hx'
  obtain ⟨y,hy,rfl⟩ := marked_relabel.mp hy'
  exact h _ _ (hx.mono (S.sub i)) (hy.mono (S.sub j)) (S.before i j ij x y hx hy)

theorem successive (h : Rides F τ u v) (hs : ∃ o, Nonempty (Successive F o t k)) :
    ∃ w, Nonempty (Successive (relabel τ F) w t k) := by
  obtain ⟨o,hs⟩ := hs
  obtain ⟨w,hw⟩ := h.recut o
  exact ⟨w,hw.successive_at hs⟩

#print axioms Row.relabel_family
#print axioms crosscap
#print axioms handle
#print axioms nested_at
#print axioms nested
#print axioms successive_at
#print axioms successive

end Rides
end GNRS.Bend
