import Proofs.Combinatorics.GNRSFlatLayers
import Proofs.Combinatorics.GNRSFlatMesh
import Proofs.Combinatorics.GNRSStripClique

/-!
# Buffered windows in a mesh with the transaction as central row

Use two concentric buffers. The outer one makes the different local
crosses disjoint. The inner one prevents anything leaving a candidate
band without first meeting the guard bars. Both windows are aligned in
the mesh, so a large packing in either one gives a clique.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Flat Set

variable {V : Type*} {G : SimpleGraph V} {p w h n k : ℕ}

/-- Window intervals in increasing order, leaving two guard
columns at both ends of each interval. -/
structure Blocks (w n : ℕ) where
  left : Fin n → ℕ
  right : Fin n → ℕ
  start : ∀ i, 2 ≤ left i
  ordered : ∀ i, left i ≤ right i
  stop : ∀ i, right i + 2 < w
  gap : ∀ ⦃i j⦄, i < j → right i + 5 ≤ left j

/-- With no constraint on the spacing other than the buffers, a
window of b+1 central cells costs b+5 columns. -/
def blocks (b : ℕ) (wide : n*(b+5) ≤ w) : Blocks w n where
  left i := i.val*(b+5)+2
  right i := i.val*(b+5)+2+b
  start _ := by omega
  ordered _ := by omega
  stop i := by
    have bound := (Nat.mul_le_mul_right (b+5) i.isLt).trans wide
    rw [Nat.succ_mul] at bound
    omega
  gap i j lt := by
    have bound := Nat.mul_le_mul_right (b+5) (show i.val+1 ≤ j.val from lt)
    rw [Nat.succ_mul] at bound
    omega

/-- S contains the whole central row. No other row uses any
vertex of S. The interior margin allows the second jump packing. -/
structure Belt (G : SimpleGraph V) (S : Set V) (p w h k : ℕ) extends Mesh G w h where
  above : 6*p+3 ≤ k
  below : k+6*p+3 < h
  inside : ∀ ⦃x⦄, x < w → cell x k ⊆ S
  outside : ∀ ⦃x y⦄, x < w → y < h → y ≠ k → Disjoint S (cell x y)

namespace Belt

variable {S : Set V} (M : Belt G S p w h k) (U : Blocks w n) {i j : Fin n}
  {x y l r : ℕ} {v : V}

/-- A side number is the distance in columns from the core.
Each extra column on either side costs 2p+1 rows in the outer grid. -/
def zone (l : ℕ) (i : Fin n) : Set V :=
  {v | ∃ x < w, ∃ y < h, v ∈ M.cell x y ∧ U.left i ≤ x+l ∧ x ≤ U.right i+l ∧
    k ≤ y+l*(2*p+1) ∧ y ≤ k+l*(2*p+1)}

lemma coord (mem : v ∈ M.zone U l i) (hx : x < w) (hy : y < h) (hv : v ∈ M.cell x y) :
    U.left i ≤ x+l ∧ x ≤ U.right i+l ∧ k ≤ y+l*(2*p+1) ∧ y ≤ k+l*(2*p+1) := by
  obtain ⟨a,ha,b,hb,m,t⟩ := mem
  obtain ⟨rfl,rfl⟩ := M.unique ha hb hx hy m hv
  exact t

def layers : Layers M.marks (Fin n) 2 where
  zone := M.zone U
  mono l r lr _ i := by
    rintro v ⟨x,hx,y,hy,h,a,b,c,d⟩
    have := Nat.mul_le_mul_right (2*p+1) lr
    exact ⟨x,hx,y,hy,h,by omega,by omega,by omega,by omega⟩
  marked _ := by
    rintro v ⟨x,hx,y,hy,h,_⟩
    exact M.marked hx hy h
  apart i j ne := by
    apply Set.disjoint_left.mpr
    rintro v ⟨x,hx,y,hy,h,a,b,_⟩ m
    obtain ⟨c,d,_⟩ := M.coord U m hx hy h
    rcases lt_or_gt_of_ne ne with lt|lt
    · have := U.gap lt; omega
    have := U.gap lt; omega

/-- Both layers satisfy the exact row and column margins of the
mesh jump theorem. -/
theorem aligned (hl : l < 2) :
    M.toMesh.Aligned ((M.layers U).layer hl) p (k-l*(2*p+1)) (k+l*(2*p+1)) := by
  have up := M.above
  have dn := M.below
  have depth := Nat.mul_le_mul_right (2*p+1) (show l ≤ 1 by omega)
  rw [one_mul] at depth
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · intro i v x y m hx hy h
    obtain ⟨_,_,a,b⟩ := M.coord U (l := l) (i := i) m hx hy h
    omega
  · intro i j v z x y a b ne m t hx hy ha hb h k
    obtain ⟨r,s,_⟩ := M.coord U (l := l) (i := i) m hx hy h
    obtain ⟨c,d,_⟩ := M.coord U (l := l) (i := j) t ha hb k
    rcases lt_or_gt_of_ne ne with lt|lt
    · have := U.gap lt; omega
    have := U.gap lt; omega
  intro i v z x y a b m t hx hy ha hb h r low high
  obtain ⟨first,last,_⟩ := M.coord U (l := l) (i := i) m hx hy h
  by_contra bad
  apply t
  refine ⟨a,ha,b,hb,r,by omega,by omega,?_,?_⟩ <;> rw [Nat.succ_mul] <;> omega

end Belt
#print axioms Blocks
#print axioms blocks
#print axioms Belt
#print axioms Belt.zone
#print axioms Belt.coord
#print axioms Belt.layers
#print axioms Belt.aligned
end GNRS.Strip
