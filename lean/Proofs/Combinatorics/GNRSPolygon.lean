import Proofs.Combinatorics.GNRSAssemblyTree
import Mathlib.Order.Preorder.Finite

/-!
# Triangles from an ordered family of noncrossing edges

For §11.2 of `Papers/gnrs-article.tex`, avoid any topological
triangulation theorem. Use Mathlib's `Set.Finite.exists_le_maximal`
on ordered pairs of positions. In a maximal family, the extreme
neighbors of any position themselves form a chord. The resulting
triangles cover every chord and will be the bags of a decomposition.
-/

noncomputable section
open scoped Classical
namespace GNRS.Polygon
open SimpleGraph Finset

variable {n : ℕ}

/-- Edges are recorded in increasing order. Only that part of the
relation will be used, and diagonal pairs will be harmless. -/
abbrev Chords (n : ℕ) := Set (Fin (n+1) × Fin (n+1))

/-- Distinct endpoints of two chords do not alternate. -/
def Compatible (D : Chords n) : Prop :=
  ∀ ⦃a b c d⦄, a < b → b < c → c < d → (a,c) ∈ D → (b,d) ∈ D → False

/-- A maximal family of noncrossing chords, with no lower bound on
the perimeter size other than nonemptiness. -/
structure Complete (n : ℕ) where
  D : Chords n
  max : Maximal Compatible D

theorem complete {E : Chords n} (he : Compatible E) :
    ∃ T : Complete n, E ⊆ T.D := by
  obtain ⟨D, sub, h⟩ := (Set.toFinite {D : Chords n | Compatible D}).exists_le_maximal
    (show E ∈ {D | Compatible D} from he)
  exact ⟨⟨D,h⟩, sub⟩

namespace Complete
variable (T : Complete n) {a b c d i j : Fin (n+1)}

/-- It suffices to check both possible orders of one new chord
relative to each old chord. -/
lemma add (a b : Fin (n+1))
    (right : ∀ x y, a < x → x < b → b < y → (x,y) ∈ T.D → False)
    (left : ∀ x y, x < a → a < y → y < b → (x,y) ∈ T.D → False) :
    (a,b) ∈ T.D := by
  have ok : Compatible (insert (a,b) T.D) := by
    intro i j k l ij jk kl e f
    rcases Set.mem_insert_iff.mp e with h | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rcases Set.mem_insert_iff.mp f with hf | hf
      · exact ij.ne (Prod.mk.inj hf).1.symm
      · exact right _ _ ij jk kl hf
    · rcases Set.mem_insert_iff.mp f with hf | hf
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
        exact left _ _ ij jk kl h
      · exact T.max.1 ij jk kl h hf
  exact T.max.2 ok (Set.subset_insert _ _) (Set.mem_insert _ _)

/-- Empty intervals, neighboring positions, and the wrap are always
present. The empty case makes the extrema total on singleton lists. -/
lemma narrow (h : b.val ≤ a.val + 1) : (a,b) ∈ T.D :=
  T.add a b (by intros; omega) (by intros; omega)

lemma wrap : (0, Fin.last n) ∈ T.D :=
  T.add _ _ (fun _ y _ _ h _ => (Fin.le_last y).not_gt h)
    (fun x _ h _ _ _ => (Fin.zero_le x).not_gt h)

/-- Positions with a chord ending at the given position. -/
def prev (i : Fin (n+1)) := univ.filter (fun j => (j,i) ∈ T.D)

/-- Positions with a chord starting at the given position. -/
def after (i : Fin (n+1)) := univ.filter (fun j => (i,j) ∈ T.D)

lemma mem_prev : j ∈ T.prev i ↔ (j,i) ∈ T.D := by simp [prev]
lemma mem_after : j ∈ T.after i ↔ (i,j) ∈ T.D := by simp [after]

/-- Extreme neighbors, possibly the position itself at an endpoint. -/
def lo (i : Fin (n+1)) :=
  (T.prev i).min' ⟨i, T.mem_prev.mpr (T.narrow (by omega))⟩

def hi (i : Fin (n+1)) :=
  (T.after i).max' ⟨i, T.mem_after.mpr (T.narrow (by omega))⟩

lemma lo_chord (i) : (T.lo i, i) ∈ T.D := T.mem_prev.mp (min'_mem _ _)
lemma hi_chord (i) : (i, T.hi i) ∈ T.D := T.mem_after.mp (max'_mem _ _)

lemma lo_le (e : (j,i) ∈ T.D) : T.lo i ≤ j := min'_le _ _ (T.mem_prev.mpr e)
lemma le_hi (e : (i,j) ∈ T.D) : j ≤ T.hi i := le_max' _ _ (T.mem_after.mpr e)

lemma lo_self (i) : T.lo i ≤ i := T.lo_le (T.narrow (by omega))
lemma self_hi (i) : i ≤ T.hi i := T.le_hi (T.narrow (by omega))

lemma lo_lt (h : i ≠ 0) : T.lo i < i := by
  have hp : 0 < i.val := (Fin.zero_le i).lt_of_ne h.symm
  let j : Fin (n+1) := ⟨i.val - 1, by omega⟩
  have he : (j,i) ∈ T.D := T.narrow (by dsimp [j]; omega)
  exact (T.lo_le he).trans_lt (show i.val - 1 < i.val by omega)

lemma lt_hi (h : i ≠ Fin.last n) : i < T.hi i := by
  have hp : i.val < n := (Fin.le_last i).lt_of_ne h
  let j : Fin (n+1) := ⟨i.val + 1, by omega⟩
  have he : (i,j) ∈ T.D := T.narrow (by dsimp [j]; omega)
  exact lt_of_lt_of_le (show i.val < j.val from Nat.lt_succ_self _) (T.le_hi he)

/-- A chord crossing the segment between the two extreme neighbors
would cross one incident chord or would violate extremality. -/
theorem bridge (i : Fin (n+1)) : (T.lo i, T.hi i) ∈ T.D := by
  apply T.add
  · intro x y lx xh hy e
    rcases lt_trichotomy x i with h | rfl | h
    · exact T.max.1 lx h ((T.self_hi i).trans_lt hy) (T.lo_chord i) e
    · exact hy.not_ge (T.le_hi e)
    · exact T.max.1 h xh hy (T.hi_chord i) e
  · intro x y xl ly yh e
    rcases lt_trichotomy y i with h | rfl | h
    · exact T.max.1 xl ly h e (T.lo_chord i)
    · exact xl.not_ge (T.lo_le e)
    · exact T.max.1 (xl.trans_le (T.lo_self i)) h yh e (T.hi_chord i)

/-- Either the first endpoint has no farther right neighbor, or the
second has no farther left neighbor. -/
lemma extreme (lt : i < j) (e : (i,j) ∈ T.D) : T.hi i = j ∨ T.lo j = i := by
  rcases (T.le_hi e).eq_or_lt with h | h
  · exact .inl h.symm
  rcases (T.lo_le e).eq_or_lt with f | f
  · exact .inr f
  exact (T.max.1 f lt h (T.lo_chord j) (T.hi_chord i)).elim

#print axioms _root_.GNRS.Polygon.complete
#print axioms add
#print axioms narrow
#print axioms wrap
#print axioms mem_prev
#print axioms mem_after
#print axioms lo_chord
#print axioms hi_chord
#print axioms lo_le
#print axioms le_hi
#print axioms lo_self
#print axioms self_hi
#print axioms lo_lt
#print axioms lt_hi
#print axioms bridge
#print axioms extreme

end Complete
end GNRS.Polygon
