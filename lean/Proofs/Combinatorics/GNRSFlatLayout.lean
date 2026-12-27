import Proofs.Combinatorics.GNRSFlatRect
import Proofs.Combinatorics.GNRSFlatHull

/-!
# Eight layers of aligned square windows

The outermost layer is a buffer for the hull of level seven.
One ring in that hull will face the exterior, leaving enough inner
layers to force every flap with at most three contacts to stay away
from the central square. The horizontal spacing and the vertical
padding are the ones used in the packing argument.
-/

namespace GNRS.Flat
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {w h p s N : ℕ}

/-- Coordinates for N windows with cores of side length at least s+1.
The inequalities leave vertical space for a clique router of order p.
All column and row intervals are inclusive. -/
structure Layout (w h p s N : ℕ) where
  left : ℕ → Fin N → ℕ
  right : ℕ → Fin N → ℕ
  top : ℕ → ℕ
  bot : ℕ → ℕ
  base_w : ∀ i, left 0 i+s ≤ right 0 i
  base_h : top 0+s ≤ bot 0
  west : ∀ ⦃k⦄, k < 8 → ∀ i, left (k+1) i+2 ≤ left k i
  east : ∀ ⦃k⦄, k < 8 → ∀ i, right k i+2 ≤ right (k+1) i
  north : ∀ ⦃k⦄, k < 8 → top (k+1)+2*p+1 ≤ top k
  south : ∀ ⦃k⦄, k < 8 → bot k+2*p+1 ≤ bot (k+1)
  room_top : 4*p+2 ≤ top 8
  room_bot : bot 8+4*p+2 < h
  width : ∀ i, right 8 i < w
  space : ∀ ⦃i j⦄, i < j → right 8 i+2 ≤ left 8 j

namespace Layout

/-- The displayed order can be much larger than necessary.
Only its dependence on p, s and N matters. -/
theorem exists_size (p s N : ℕ) :
    ∃ R, ∀ m ≥ R, Nonempty (Layout m m p s N) := by
  let d := 2*p+2
  let stride := 16*d+s+2
  let x (i : Fin N) := i.val*stride+8*d
  let y := 4*p+2+8*d
  refine ⟨N*stride+(y+s+8*d+4*p+3),?_⟩
  intro m hm
  refine ⟨⟨fun k i => x i-k*d,fun k i => x i+s+k*d,fun k => y-k*d,
    fun k => y+s+k*d,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    simp
  · simp
  · intro k hk i
    have := Nat.mul_le_mul_right d (show k+1 ≤ 8 from hk)
    rw [Nat.succ_mul k d] at this ⊢
    have : 2 ≤ d := by unfold d; omega
    unfold x
    omega
  · intro k _ i
    rw [Nat.succ_mul k d]
    have : 2 ≤ d := by unfold d; omega
    omega
  · intro k hk
    have := Nat.mul_le_mul_right d (show k+1 ≤ 8 from hk)
    rw [Nat.succ_mul k d] at this ⊢
    have : 2*p+1 ≤ d := by unfold d; omega
    unfold y
    omega
  · intro k _
    rw [Nat.succ_mul k d]
    have : 2*p+1 ≤ d := by unfold d; omega
    omega
  · unfold y
    omega
  · omega
  · intro i
    have := Nat.mul_le_mul_right stride (show i.val+1 ≤ N from i.isLt)
    rw [Nat.succ_mul] at this
    have : 16*d+s+2 = stride := rfl
    unfold x
    omega
  intro i j ij
  have := Nat.mul_le_mul_right stride (show i.val+1 ≤ j.val from ij)
  rw [Nat.succ_mul] at this
  have : 16*d+s+2 = stride := rfl
  unfold x
  omega

variable (L : Layout w h p s N) {k m : ℕ}

theorem nested (km : k ≤ m) (end' : m ≤ 8) (i : Fin N) :
    L.left m i ≤ L.left k i ∧ L.right k i ≤ L.right m i ∧
    L.top m ≤ L.top k ∧ L.bot k ≤ L.bot m := by
  induction m, km using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  | succ m _ ih =>
    have := ih (by omega)
    have := L.west end' i
    have := L.east end' i
    have := L.north end'
    have := L.south end'
    omega

theorem rows (hk : k ≤ 8) :
    4*p+2 ≤ L.top k ∧ L.top k ≤ L.bot k ∧ L.bot k+4*p+2 < h := by
  have spans {m} (km : k ≤ m) (ok : m ≤ 8) :
      L.top m ≤ L.top k ∧ L.bot k ≤ L.bot m := by
    induction m, km using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ m _ ih =>
      have := ih (by omega)
      have := L.north ok
      have := L.south ok
      omega
  have tb : L.top k ≤ L.bot k := by
    clear spans
    induction k with
    | zero => have := L.base_h; omega
    | succ k ih =>
      have := ih (by omega)
      have := L.north hk
      have := L.south hk
      omega
  have := spans hk le_rfl
  have := L.room_top
  have := L.room_bot
  omega

theorem cols (hk : k ≤ 8) (i : Fin N) :
    L.left k i ≤ L.right k i ∧ L.right k i < w := by
  have := L.nested (Nat.zero_le _) hk i
  have := L.nested hk le_rfl i
  have := L.width i
  have := L.base_w i
  omega

theorem gap (hk : k ≤ 8) {i j : Fin N} (lt : i < j) :
    L.right k i+2 ≤ L.left k j := by
  have := L.nested hk le_rfl i
  have := L.nested hk le_rfl j
  have := L.space lt
  omega

variable (M : Mesh G w h)

/-- The family of marked rectangular windows to which screening is
applied. -/
def layers : Layers M.marks (Fin N) 8 where
  zone k i := M.rect (L.left k i) (L.right k i) (L.top k) (L.bot k)
  mono k m km ok i := by
    obtain ⟨x,y,a,b⟩ := L.nested km ok i
    exact M.rect_mono x y a b
  marked i := M.rect_marks (L.width i) (by have := L.room_bot; omega)
  apart i j ne := by
    have bh : L.bot 8 < h := by have := L.room_bot; omega
    apply M.rect_dis (L.width i) bh (L.width j) bh
    rcases lt_or_gt_of_ne ne with lt | gt
    · have := L.space lt
      omega
    have := L.space gt
    omega

theorem locate (hk : k ≤ 8) {i z x y} (hz : z ∈ (L.layers M).zone k i)
    (xw : x < w) (yh : y < h) (cell : z ∈ M.cell x y) :
    L.left k i ≤ x ∧ x ≤ L.right k i ∧ L.top k ≤ y ∧ y ≤ L.bot k := by
  obtain ⟨u,v,a,b,c,d,e⟩ := hz
  have := L.cols hk i
  have := L.rows hk
  have := M.unique xw yh (by omega) (by omega) cell e
  omega

theorem aligned (hk : k < 8) :
    M.Aligned ((L.layers M).layer hk) p (L.top k) (L.bot k) := by
  obtain ⟨up,_,down⟩ := L.rows hk.le
  refine ⟨up,down,?_,?_,?_⟩
  · intro i z x y hz xw yh cell
    exact (L.locate M hk.le hz xw yh cell).2.2
  · intro i j z t x y u v ne hz ht xw yh uw vh cell other
    have := L.locate M hk.le hz xw yh cell
    have := L.locate M hk.le ht uw vh other
    rcases lt_or_gt_of_ne ne with lt | gt
    · have := L.gap hk.le lt
      omega
    have := L.gap hk.le gt
    omega
  intro i z t x y u v hz out xw yh uw vh cell other hi lo
  have := L.locate M hk.le hz xw yh cell
  have := L.west hk i
  have := L.east hk i
  have := L.north hk
  have := L.south hk
  by_contra bad
  exact out (M.sub_rect (by omega) (by omega) (by omega) (by omega) other)

#print axioms exists_size
#print axioms layers
#print axioms aligned

end Layout
end GNRS.Flat
