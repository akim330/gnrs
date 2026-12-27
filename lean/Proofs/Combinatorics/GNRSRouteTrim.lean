import Proofs.Combinatorics.GNRSRoutePacking

/-!
# Strict improvement by one or two new connections

Remove one old chord. Insert a replacement, or two disjoint pieces
of the old route. Each new core may be arbitrarily placed inside
the old core provided that it omits at least one point.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M N : Family n} {p q : Chord n} {U W : Boxes V n}

/-- No new core contains the middle of the removed chord. -/
structure Trim (G H : SimpleGraph V) (f : Fin n → V) (M : Family n)
    (U : Boxes V n) (p : Chord n) (N : Family n) (W : Boxes V n) : Prop
    extends Packing G H f N W where
  sub : ∀ t ∈ N, ∃ j ∈ M, (W t).core ⊆ (U j).core
  loss : ∀ t ∈ N, ¬ (U p).core ⊆ (W t).core

lemma Packing.erase (h : Packing G H f M U) (hp : p ∈ M) :
    Trim G H f M U p (M.erase p) U := by
  refine ⟨h.mono (Finset.erase_subset _ _),?_,?_⟩
  · exact fun t ht => ⟨t,(Finset.mem_erase.mp ht).2,Subset.rfl⟩
  intro t ht s
  obtain ⟨ne,tm⟩ := Finset.mem_erase.mp ht
  obtain ⟨x,hx⟩ := inhabited (h.holds _ hp).conn
  exact Set.disjoint_left.mp (h.apart t tm p hp ne)
    ((h.holds _ tm).inside (s hx)) ((h.holds _ hp).inside hx)

/-- Insertion uses a fresh disjoint reserve. The old value at q
is immaterial, even if this restores the original chord. -/
lemma Trim.add (h : Trim G H f M U p N W) (hp : p ∈ M)
    {B : Box V} (c : Carries G H f q B) (sm : B.core ⊂ (U p).core)
    (dis : ∀ t ∈ N, Disjoint B.body (W t).body) :
    Trim G H f M U p (insert q N) (Function.update W q B) := by
  have old (i : Chord n) (hi : i ∈ insert q N) (ne : i ≠ q) : i ∈ N :=
    (Finset.mem_insert.mp hi).resolve_left ne
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    by_cases e : i = q
    · rwa [e,Function.update_self]
    rw [Function.update_of_ne e]
    exact h.holds _ (old i hi e)
  · intro i hi j hj ne
    by_cases iq : i = q
    · subst i
      rw [Function.update_self,Function.update_of_ne ne.symm]
      exact dis j (old _ hj ne.symm)
    by_cases jq : j = q
    · subst j
      rw [Function.update_self,Function.update_of_ne iq]
      exact (dis i (old _ hi iq)).symm
    rw [Function.update_of_ne iq,Function.update_of_ne jq]
    exact h.apart i (old _ hi iq) j (old _ hj jq) ne
  · intro i hi
    by_cases e : i = q
    · rw [e,Function.update_self]
      exact ⟨p,hp,sm.1⟩
    rw [Function.update_of_ne e]
    exact h.sub _ (old _ hi e)
  intro i hi
  by_cases e : i = q
  · rw [e,Function.update_self]
    exact sm.2
  rw [Function.update_of_ne e]
  exact h.loss _ (old _ hi e)

/-- One surviving old middle witnesses the contradiction even
when a new chord would subsequently be deleted. -/
lemma Tight.obstruction (h : Tight G H f M U) (hp : p ∈ M)
    (big : 4 ≤ M.card) (s : Trim G H f M U p N W) (c : Crooked N)
    (size : N.card = M.card ∨ N.card = M.card + 1) : False := by
  obtain ⟨q,hq,t⟩ := h.retain big c size s.toPacking s.sub p hp
  exact s.loss q hq t


#print axioms Trim
#print axioms Packing.erase
#print axioms Trim.add
#print axioms Tight.obstruction

end GNRS.Route
