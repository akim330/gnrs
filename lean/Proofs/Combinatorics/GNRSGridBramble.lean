import Proofs.Combinatorics.GNRSGridBrambleSplit

/-!
# Extracting many mutually linkable paths

The majority bramble has large order by well-linkedness. Split a path
through it into pieces of large order. Any separator between two pieces
must cover the subfamily met by at least one of them, since the two
subfamilies intersect across every pair of members. Apply vertex Menger
separately to each pair.
-/

namespace GNRS.Grid
open SimpleGraph

universe u

namespace Bramble
variable {V : Type u} {G : SimpleGraph V} {A B P Q X : Set V} {k : ℕ}

/-- A walk between the two closed sides must meet the separator,
possibly at an endpoint. -/
private lemma walk_meets {x y : V} (hs : Separation G A B) (p : G.Walk x y)
    (hx : x ∈ A) (hy : y ∈ B) : ∃ z ∈ p.support, z ∈ A ∩ B := by
  induction p with
  | @nil x => exact ⟨x, by simp, hx, hy⟩
  | @cons x a y e p ih =>
    by_cases hxB : x ∈ B
    · exact ⟨x, by simp, hx, hxB⟩
    have ha : a ∈ A := by
      by_contra hn
      have : a ∈ A ∪ B := by rw [hs.cover]; exact Set.mem_univ _
      exact hs.apart x ⟨hx, hxB⟩ a ⟨this.resolve_left hn, hn⟩ e
    obtain ⟨z, hz, h⟩ := ih ha hy
    exact ⟨z, by simp [hz], h⟩

variable [Fintype V]

/-- If any member meeting `P` avoids the separator, *every* member
meeting `Q` hits it. Concatenate two internal paths at a shared vertex. -/
lemma separator_covers (hs : Separation G A B) (hp : P ⊆ A) (hq : Q ⊆ B) :
    Covers (majority G X) P (A ∩ B) ∨ Covers (majority G X) Q (A ∩ B) := by
  by_cases hc : Covers (majority G X) P (A ∩ B)
  · exact Or.inl hc
  right
  unfold Covers at hc
  push Not at hc
  obtain ⟨S, hS, ⟨x, hxP, hxS⟩, hn⟩ := hc
  rintro T hT ⟨y, hyQ, hyT⟩
  obtain ⟨z, hzS, hzT⟩ := meet hS hT
  obtain ⟨p, _, hpS⟩ := hS.1 x hxS z hzS
  obtain ⟨q, _, hqT⟩ := hT.1 z hzT y hyT
  obtain ⟨a, ha, hd⟩ := walk_meets hs (p.append q) (hp hxP) (hq hyQ)
  rcases (Walk.mem_support_append_iff _ _).mp ha with ha | ha
  · have : ((A ∩ B) ∩ S).Nonempty := ⟨a, hd, hpS a ha⟩
    exact (this.ne_empty hn).elim
  · exact ⟨a, hd, hqT a ha⟩

/-- The order of the entire bramble is inherited by a transversal. -/
lemma transversal_order (hw : WellLinked G X) (hX : 3 * k + 2 ≤ X.ncard)
    (hit : ∀ S ∈ majority G X, (P ∩ S).Nonempty) : OrderAtLeast (majority G X) P k := by
  intro D hd
  by_contra! h
  obtain ⟨S, hS, hn⟩ := survives (D := D) hw (by omega)
  obtain ⟨x, hxD, hxS⟩ := hd S hS (hit S hS)
  exact Set.disjoint_left.mp hn hxS hxD

end Bramble

open Bramble in
/-- The extraction bound `3 * r * (k+1) + 2` also handles a request for
zero paths or zero linkage size. Order `k+1` keeps every piece nonempty. -/
theorem extraction (men : Menger.{u}) : Extraction.{u} := by
  intro r k
  refine ⟨3 * (r * (k + 1)) + 2, ?_⟩
  intro V fin G X hw hX
  obtain ⟨S, hS, _⟩ := survives (D := ∅) hw (by rw [Set.ncard_empty]; omega)
  obtain ⟨P, hp, hit⟩ := transversal (Set.Subset.refl (majority G X)) ⟨S, hS⟩
  obtain ⟨Q, hQ, hd⟩ := Bramble.split (Nat.succ_pos k) (Or.inr hp)
    (transversal_order hw hX hit)
  refine ⟨Q, fun i ↦ (hQ i).2.1, hd, ?_⟩
  intro i j _
  apply men
  intro A B hs hi hj
  rcases separator_covers (X := X) hs hi hj with hc | hc
  · exact (Nat.le_succ k).trans ((hQ i).2.2 _ hc)
  · exact (Nat.le_succ k).trans ((hQ j).2.2 _ hc)

#print axioms Bramble.walk_meets
#print axioms Bramble.separator_covers
#print axioms Bramble.transversal_order
#print axioms extraction

end GNRS.Grid
