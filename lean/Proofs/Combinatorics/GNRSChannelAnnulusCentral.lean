import Proofs.Combinatorics.GNRSChannelAnnulusWing

/-!
# The middle row joining two wings

Each bar is kept as its given simple path. The two perimeter blocks
at its ends supply all contacts with the wings, and the full old
perimeter is covered by these blocks.
-/

namespace GNRS.Strip.Wing
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {k w i j : ℕ}

/-- Private bars between the two selected sets of pins. -/
structure Join (A B : Wing G S w k) (R : Set V) (P : ℕ → List V) : Prop where
  apart : Disjoint A.footprint B.footprint
  rim : R = nodes A.rim ∪ nodes B.rim
  line : ∀ ⦃i⦄, i < w → Line G (A.pin i) (B.pin i) (P i)
  sub : ∀ ⦃i⦄, i < w → nodes (P i) ⊆ S
  trim : ∀ ⦃i⦄, i < w → ∀ x ∈ P i, x ∈ R → x = A.pin i ∨ x = B.pin i
  dis : ∀ ⦃i j⦄, i < w → j < w → i ≠ j → Disjoint (nodes (P i)) (nodes (P j))

/-- The two rim blocks together, with the bar excluded. -/
def pair (A B : Wing G S w k) (i : ℕ) := A.cell i 0 ∪ B.cell i 0

/-- The complete central cell. -/
def joint (A B : Wing G S w k) (P : ℕ → List V) (i : ℕ) := A.pair B i ∪ nodes (P i)

namespace Join

variable {A B : Wing G S w k} {P : ℕ → List V} (J : Join A B R P)
include J

theorem apart_cells (hi : i < w) (hj : j < w) {r s : ℕ} (hr : r ≤ k) (hs : s ≤ k) :
    Disjoint (A.cell i r) (B.cell j s) :=
  J.apart.mono (A.here hi hr) (B.here hj hs)

theorem pairs (hi : i < w) (hj : j < w) (ne : i ≠ j) :
    Disjoint (A.pair B i) (A.pair B j) := by
  rw [pair,pair,Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
  exact ⟨⟨A.dis hi (by omega) hj (by omega) (.inl ne),J.apart_cells hi hj (by omega) (by omega)⟩,
    ⟨(J.apart_cells hj hi (by omega) (by omega)).symm,
      B.dis hi (by omega) hj (by omega) (.inl ne)⟩⟩

theorem in_rim (hi : i < w) : A.pair B i ⊆ R := by
  rw [J.rim]
  exact fun _ m => m.imp (fun h => A.rim_mem.mpr ⟨i,hi,h⟩) (fun h => B.rim_mem.mpr ⟨i,hi,h⟩)

theorem at_end (hi : i < w) {z} (hz : z ∈ P i) (hr : z ∈ R) : z ∈ A.pair B i := by
  rcases J.trim hi z hz hr with rfl | rfl
  · exact .inl (A.place hi)
  exact .inr (B.place hi)

theorem disjoint (hi : i < w) (hj : j < w) (ne : i ≠ j) :
    Disjoint (A.joint B P i) (A.joint B P j) := by
  apply Set.disjoint_left.mpr
  rintro z (a | a) (b | b)
  · exact Set.disjoint_left.mp (J.pairs hi hj ne) a b
  · exact Set.disjoint_left.mp (J.pairs hi hj ne) a (J.at_end hj b (J.in_rim hi a))
  · exact Set.disjoint_left.mp (J.pairs hi hj ne) (J.at_end hi a (J.in_rim hj b)) b
  exact Set.disjoint_left.mp (J.dis hi hj ne) a b

theorem middle_sub (hi : i < w) : A.joint B P i ⊆ S :=
  union_subset (union_subset (A.sub hi) (B.sub hi)) (J.sub hi)

theorem middle_rim (hi : i < w) : A.joint B P i ∩ R = A.pair B i := by
  ext z
  exact ⟨fun h => h.1.elim id (fun e => J.at_end hi e h.2),fun t => ⟨.inl t,J.in_rim hi t⟩⟩

theorem middle_conn (hi : i < w) : (G.induce (A.joint B P i)).Connected := by
  have h := J.line hi
  have a := induce_union_connected (A.conn hi (Nat.succ_pos k)).preconnected
    h.conn.preconnected ⟨_,A.place hi,h.start⟩
  have c := induce_union_connected a.preconnected (B.conn hi (Nat.succ_pos k)).preconnected
    ⟨_,.inr h.finish,B.place hi⟩
  rwa [union_right_comm] at c

theorem middle_cover (hi : i < w) : ∃ L : Fin 4 → List V,
    (∀ j, (L j).IsChain G.Adj ∧ (L j).Nodup ∧ nodes (L j) ⊆ A.joint B P i) ∧
    ∀ z ∈ A.joint B P i, ∃ j, z ∈ L j := by
  rw [joint,pair,A.first hi,B.first hi]
  let L (j : Fin 4) := if j.val = 0 then A.block i else if j.val = 1 then B.block i else P i
  refine ⟨L,?_,?_⟩
  · intro j
    unfold L
    split
    · exact ⟨A.chain hi,A.nd hi,fun _ h => .inl (.inl h)⟩
    split
    · exact ⟨B.chain hi,B.nd hi,fun _ h => .inl (.inr h)⟩
    exact ⟨(J.line hi).chain,(J.line hi).nd,subset_union_right⟩
  rintro z ((h | h) | h)
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  exact ⟨2,h⟩

#print axioms disjoint
#print axioms middle_rim
#print axioms middle_conn
#print axioms middle_cover

end Join
end GNRS.Strip.Wing
