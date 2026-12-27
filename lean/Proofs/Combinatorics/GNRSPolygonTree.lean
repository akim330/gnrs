import Proofs.Combinatorics.GNRSPolygon
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordering the triangles of a polygon

Give each position the bag formed by itself and its extreme
neighbors. The two boundary bags contain the endpoints of the
linear order. Each interior position has larger span than any
other triangle that uses it. Mathlib's `Tuple.sortDesc` on this
priority puts both boundary bags first and makes an incoming
edge for every later triangle available in an earlier bag.
-/

noncomputable section
open scoped Classical
namespace GNRS.Polygon.Complete
open SimpleGraph Assembly

variable {n : ℕ} (T : Complete n) {i j x : Fin (n+1)}

/-- Three positions, with repetitions discarded. -/
def bag (i : Fin (n+1)) : Set (Fin (n+1)) := {i, T.lo i, T.hi i}

lemma mem : x ∈ T.bag i ↔ x = i ∨ x = T.lo i ∨ x = T.hi i := Iff.rfl

lemma root_lo : T.lo 0 = 0 := (T.lo_self _).antisymm (Fin.zero_le _)
lemma root_hi : T.hi 0 = Fin.last n := (Fin.le_last _).antisymm (T.le_hi T.wrap)
lemma end_lo : T.lo (Fin.last n) = 0 := (T.lo_le T.wrap).antisymm (Fin.zero_le _)
lemma end_hi : T.hi (Fin.last n) = Fin.last n :=
  (Fin.le_last _).antisymm (T.self_hi _)

/-- Priorities at the endpoints exceed every interior span. -/
def priority (i : Fin (n+1)) : ℕ :=
  if i = 0 then n + 2 else if i = Fin.last n then n + 1 else (T.hi i).val - (T.lo i).val

lemma below_root (nz : i ≠ 0) : T.priority i < T.priority 0 := by
  unfold priority
  rw [ite_eq_right nz, ite_eq_left rfl]
  split <;> omega

lemma span_le (i) : (T.hi i).val - (T.lo i).val ≤ T.priority i := by
  unfold priority
  split
  · omega
  split <;> omega

lemma endpoint_priority (nz : i ≠ 0) (last : i ≠ Fin.last n) :
    T.priority i < T.priority (T.lo i) ∧ T.priority i < T.priority (T.hi i) := by
  have h : T.priority i = (T.hi i).val - (T.lo i).val := by simp [priority,nz,last]
  have ll := T.lo_lt nz
  have rr := T.lt_hi last
  constructor
  · by_cases z : T.lo i = 0
    · rw [z]
      exact T.below_root nz
    have a := T.lo_lt z
    have b := T.le_hi (T.bridge i)
    exact lt_of_lt_of_le (by omega) (T.span_le (T.lo i))
  · by_cases z : T.hi i = Fin.last n
    · rw [z, h]
      unfold priority
      rw [ite_eq_left (rfl : Fin.last n = Fin.last n)]
      split <;> omega
    have a := T.lt_hi z
    have b := T.lo_le (T.bridge i)
    exact lt_of_lt_of_le (by omega) (T.span_le (T.hi i))

/-- If an interior position occurs anywhere else, that triangle has
strictly lower priority. -/
lemma elsewhere (nz : x ≠ 0) (last : x ≠ Fin.last n) (hx : x ∈ T.bag j)
    (ne : x ≠ j) : T.priority j < T.priority x := by
  rcases (T.mem.mp hx).resolve_left ne with h | h
  · have a : j ≠ 0 := fun e => nz (h.trans (e.symm ▸ T.root_lo))
    have b : j ≠ Fin.last n := fun e => nz (h.trans (e.symm ▸ T.end_lo))
    rw [h]
    exact (T.endpoint_priority a b).1
  · have a : j ≠ 0 := fun e => last (h.trans (e.symm ▸ T.root_hi))
    have b : j ≠ Fin.last n := fun e => last (h.trans (e.symm ▸ T.end_hi))
    rw [h]
    exact (T.endpoint_priority a b).2

/-- A containing triangle for every chord. -/
lemma edge_bag (lt : i < j) (e : (i,j) ∈ T.D) :
    ∃ z, i ∈ T.bag z ∧ j ∈ T.bag z := by
  rcases T.extreme lt e with h | h
  · exact ⟨i, T.mem.mpr (.inl rfl), T.mem.mpr (.inr (.inr h.symm))⟩
  · exact ⟨j, T.mem.mpr (.inr (.inl h.symm)), T.mem.mpr (.inl rfl)⟩

/-- Except at zero, a common higher-priority bag contains every
element of this triangle that could have appeared earlier. -/
lemma parent_exists (nz : i ≠ 0) : ∃ j, T.priority i < T.priority j ∧
    ∀ k, k ≠ i → T.priority i ≤ T.priority k → T.bag i ∩ T.bag k ⊆ T.bag j := by
  by_cases last : i = Fin.last n
  · refine ⟨0, T.below_root nz, ?_⟩
    rintro k _ _ x ⟨hx,_⟩
    rw [T.mem, last, T.end_lo, T.end_hi] at hx
    rw [T.mem, T.root_lo, T.root_hi]
    tauto
  have ext := T.extreme ((T.lo_lt nz).trans (T.lt_hi last)) (T.bridge i)
  have key (k) (ne : k ≠ i) (le : T.priority i ≤ T.priority k)
      {x} (hx : x ∈ T.bag i ∩ T.bag k) : x = T.lo i ∨ x = T.hi i := by
    rcases T.mem.mp hx.1 with rfl | e
    · exact (le.not_gt (T.elsewhere nz last hx.2 ne.symm)).elim
    · exact e
  rcases ext with h | h
  · refine ⟨T.lo i, (T.endpoint_priority nz last).1, ?_⟩
    intro k ne le x hx
    rw [T.mem,h]
    exact (key k ne le hx).imp_right Or.inr
  · refine ⟨T.hi i, (T.endpoint_priority nz last).2, ?_⟩
    intro k ne le x hx
    rw [T.mem,h]
    exact (key k ne le hx).symm.imp_right Or.inl

/-- Sort the positions once, leaving the original cyclic order
unchanged inside each bag. -/
def index : Equiv.Perm (Fin (n+1)) := Tuple.sortDesc T.priority

lemma decreasing (le : j ≤ i) : T.priority (T.index i) ≤ T.priority (T.index j) :=
  Tuple.antitone_sortDesc T.priority le

lemma index_zero : T.index 0 = 0 := by
  by_contra h
  have e := T.decreasing (Fin.zero_le (T.index.symm 0))
  rw [Equiv.apply_symm_apply] at e
  exact (T.below_root h).not_ge e

/-- The ordered family, ready for the repository's tree format. -/
lemma numbered (i : Fin (n+1)) :
    ∃ j, (i ≠ 0 → j < i) ∧
      ∀ k, k < i → T.bag (T.index i) ∩ T.bag (T.index k) ⊆ T.bag (T.index j) := by
  by_cases z : i = 0
  · subst i
    exact ⟨0, fun h => (h rfl).elim, fun k h => ((Fin.zero_le k).not_gt h).elim⟩
  have ne : T.index i ≠ 0 := fun e => z (T.index.injective (e.trans T.index_zero.symm))
  obtain ⟨j, lt, inc⟩ := T.parent_exists ne
  refine ⟨T.index.symm j, fun _ => lt_of_not_ge ?_, ?_⟩
  · intro h
    have e := T.decreasing h
    rw [Equiv.apply_symm_apply] at e
    exact lt.not_ge e
  · intro k h
    rw [Equiv.apply_symm_apply]
    exact inc _ (T.index.injective.ne h.ne) (T.decreasing h.le)

end GNRS.Polygon.Complete

namespace GNRS.Polygon
open SimpleGraph Assembly

/-- The cycle of consecutive perimeter positions, with one edge
at size two and no edges at size one. -/
def rim (n : ℕ) : SimpleGraph (Fin (n+1)) :=
  SimpleGraph.fromRel fun i j => i.val + 1 = j.val ∨ (i = 0 ∧ j = Fin.last n)

variable {n : ℕ} {E : Chords n} {i j : Fin (n+1)}

/-- Maximality supplies every edge of the cycle. -/
lemma Complete.covers_rim (T : Complete n) (e : (rim n).Adj i j) :
    ∃ z, i ∈ T.bag z ∧ j ∈ T.bag z := by
  have ordered {a b : Fin (n+1)} (ne : a ≠ b)
      (h : a.val + 1 = b.val ∨ (a = 0 ∧ b = Fin.last n)) :
      ∃ z, a ∈ T.bag z ∧ b ∈ T.bag z := by
    rcases h with h | ⟨rfl,rfl⟩
    · exact T.edge_bag (by omega) (T.narrow h.ge)
    · exact T.edge_bag ((Fin.zero_le _).lt_of_ne ne) T.wrap
  rcases (fromRel_adj _ _ _).mp e with ⟨ne, h | h⟩
  · exact ordered ne h
  · obtain ⟨z, hy, hx⟩ := ordered ne.symm h
    exact ⟨z,hx,hy⟩

/-- A genuine tree decomposition of the perimeter, in which all the
specified diagonals also have a common bag. Isolated positions and
vacuous diagonal sets are permitted. -/
theorem tree (ok : Compatible E) : ∃ T : Decomposition (rim n) n,
    (∀ i, ∃ a b c, T.bag i = {a,b,c}) ∧
      ∀ i j, i < j → (i,j) ∈ E → ∃ z, i ∈ T.bag z ∧ j ∈ T.bag z := by
  obtain ⟨D,sub⟩ := complete ok
  choose p early inc using D.numbered
  let T : Decomposition (rim n) n := {
    bag := fun k => D.bag (D.index k)
    parent := p
    earlier := early
    running := fun {i j x} lt hi hj => inc i j lt ⟨hi,hj⟩
    cover := fun x => ⟨D.index.symm x, by rw [Equiv.apply_symm_apply]; exact D.mem.mpr (.inl rfl)⟩
    edge := by
      intro x y e
      obtain ⟨z, hz⟩ := D.covers_rim e
      exact ⟨D.index.symm z, by rw [Equiv.apply_symm_apply]; exact hz⟩ }
  refine ⟨T, fun i => ⟨_,_,_,rfl⟩, ?_⟩
  intro i j lt e
  obtain ⟨z, hz⟩ := D.edge_bag lt (sub e)
  exact ⟨D.index.symm z, by dsimp [T]; rw [Equiv.apply_symm_apply]; exact hz⟩

#print axioms Complete.mem
#print axioms Complete.root_lo
#print axioms Complete.root_hi
#print axioms Complete.end_lo
#print axioms Complete.end_hi
#print axioms Complete.below_root
#print axioms Complete.span_le
#print axioms Complete.endpoint_priority
#print axioms Complete.elsewhere
#print axioms Complete.edge_bag
#print axioms Complete.parent_exists
#print axioms Complete.decreasing
#print axioms Complete.index_zero
#print axioms Complete.numbered
#print axioms Complete.covers_rim
#print axioms tree

end GNRS.Polygon
