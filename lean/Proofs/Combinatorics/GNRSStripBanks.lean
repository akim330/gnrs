import Proofs.Combinatorics.GNRSStripLinks
import Proofs.Combinatorics.GNRSBendPairGrid

/-!
# Contracting the exterior grids to the swapped contacts

On each row take a connected interval from a selected column to
just before the next one. The chosen columns can be different on
the two banks. The rows are numbered from the seam outwards.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {D : Set V} {p q w : ℕ}

/-- The two exterior grids use neither vertices of the central
region nor common vertices. Rows are numbered from the inside. -/
structure Banks (G : SimpleGraph V) (D : Set V) (p w : ℕ) where
  cell : Bool → ℕ → ℕ → Set V
  conn : ∀ s ⦃r x⦄, r ≤ 2*p → x < w → (G.induce (cell s r x)).Connected
  off : ∀ s ⦃r x⦄, r ≤ 2*p → x < w → Disjoint D (cell s r x)
  dis : ∀ ⦃s t r u x y⦄, r ≤ 2*p → u ≤ 2*p → x < w → y < w →
    (s ≠ t ∨ r ≠ u ∨ x ≠ y) → Disjoint (cell s r x) (cell t u y)
  hor : ∀ s ⦃r x⦄, r ≤ 2*p → x+1 < w → Touch G (cell s r x) (cell s r (x+1))
  ver : ∀ s ⦃r x⦄, r < 2*p → x < w → Touch G (cell s r x) (cell s (r+1) x)

namespace Banks

variable (B : Banks G D p w) {s t : Bool} {i j r u : ℕ}

def front (s : Bool) := B.cell s 0

variable (A : Links G D B.front w q)

/-- Columns absorbed into one of the narrower grid's cells. -/
def band (s : Bool) (i : ℕ) : Span :=
  ⟨A.col s i,if i+1 < 2*q then A.col s (i+1)-1 else A.col s i⟩

lemma hit (s : Bool) (i : ℕ) : (B.band A s i).holds (A.col s i) := by
  refine ⟨le_rfl,?_⟩
  unfold band
  dsimp only
  split
  · next h => have := A.inc s (Nat.lt_add_one i) h; omega
  exact le_rfl

lemma bound (s : Bool) (hi : i < 2*q) : (B.band A s i).hi < w := by
  unfold band
  dsimp only
  split
  · next h => have := A.bound s h; omega
  exact A.bound s hi

lemma next (s : Bool) (hi : i+1 < 2*q) :
    (B.band A s i).hi + 1 = A.col s (i+1) := by
  simp only [band,ite_eq_left hi]
  have := A.inc s (Nat.lt_add_one i) hi
  omega

lemma earlier (s : Bool) (ij : i < j) (hj : j < 2*q) :
    (B.band A s i).hi < (B.band A s j).lo := by
  have cut := B.next A s (i := i) (by omega)
  change _ < A.col s j
  rcases (show i+1 ≤ j by omega).eq_or_lt with eq|lt
  · subst j; omega
  have := A.inc s lt hj
  omega

def row (s : Bool) (i r : ℕ) := segment (B.cell s r) (B.band A s i)

lemma part (s : Bool) (i r : ℕ) : B.cell s r (A.col s i) ⊆ B.row A s i r :=
  fun _ h => ⟨_,B.hit A s i,h⟩

lemma connected (s : Bool) (hi : i < 2*q) (hr : r ≤ 2*p) :
    (G.induce (B.row A s i r)).Connected := by
  have last := B.bound A s hi
  exact segment_conn (u := (B.band A s i).hi)
    (fun _ h => B.conn s hr (lt_of_le_of_lt h last))
    (fun _ h => B.hor s hr (lt_of_le_of_lt h last))
    ((B.hit A s i).1.trans (B.hit A s i).2) le_rfl

lemma outside (s : Bool) (hi : i < 2*q) (hr : r ≤ 2*p) : Disjoint D (B.row A s i r) := by
  apply Set.disjoint_left.mpr
  rintro v h ⟨x,m,k⟩
  exact Set.disjoint_left.mp (B.off s hr (lt_of_le_of_lt m.2 (B.bound A s hi))) h k

lemma separate (hi : i < 2*q) (hj : j < 2*q) (hr : r ≤ 2*p) (hu : u ≤ 2*p)
    (ne : s ≠ t ∨ r ≠ u ∨ i ≠ j) : Disjoint (B.row A s i r) (B.row A t j u) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨x,m,h⟩ ⟨y,n,k⟩
  refine Set.disjoint_left.mp (B.dis hr hu (lt_of_le_of_lt m.2 (B.bound A s hi))
    (lt_of_le_of_lt n.2 (B.bound A t hj)) ?_) h k
  rcases ne with a | b | c
  · exact .inl a
  · exact .inr (.inl b)
  by_cases a : s = t
  · subst t
    right; right
    rcases lt_or_gt_of_ne c with d|d
    · exact ne_of_lt (lt_of_le_of_lt m.2 (lt_of_lt_of_le (B.earlier A s d hj) n.1))
    exact ne_of_gt (lt_of_le_of_lt n.2 (lt_of_lt_of_le (B.earlier A s d hi) m.1))
  exact .inl a

lemma horizontal (s : Bool) (hi : i+1 < 2*q) (hr : r ≤ 2*p) :
    Touch G (B.row A s i r) (B.row A s (i+1) r) := by
  have h := B.next A s hi
  have touch := B.hor s (x := (B.band A s i).hi) hr (h ▸ A.bound s hi)
  rw [h] at touch
  exact touch.mono (fun _ m => ⟨_,⟨(B.hit A s i).2,le_rfl⟩,m⟩) (B.part A _ _ _)

lemma vertical (s : Bool) (hi : i < 2*q) (hr : r < 2*p) :
    Touch G (B.row A s i r) (B.row A s i (r+1)) :=
  (B.ver s hr (A.bound s hi)).mono (B.part A s i _) (B.part A s i _)

end Banks
#print axioms Banks
#print axioms Banks.front
#print axioms Banks.band
#print axioms Banks.hit
#print axioms Banks.bound
#print axioms Banks.next
#print axioms Banks.earlier
#print axioms Banks.row
#print axioms Banks.part
#print axioms Banks.connected
#print axioms Banks.outside
#print axioms Banks.separate
#print axioms Banks.horizontal
#print axioms Banks.vertical
end GNRS.Strip
