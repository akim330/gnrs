import Proofs.Combinatorics.GNRSAugmentBasic
import Proofs.Combinatorics.GNRSAugmentSide
import Proofs.Combinatorics.GNRSEarRoutes

/-!
# From a routed leap to terminal pairs and their separating columns

Keep the connected reserves of both families. The disjoint matching on
their union ensures that both ends of each jump avoid all column ends.
Thus the Boolean Hamming distance on rim vertices counts exactly the
separating columns, including between the designated major ends.
-/

namespace GNRS.Augment
open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {n : ℕ} {f : Fin n → V}
  {P Q : Bend.Family n} {U : Bend.Chord n → Set V}

/-- Either orientation of each chord gives the same set of terminals
inside its reserve. The terminal set includes all unused rim vertices. -/
lemma input_pairs (routes : Ear.Routes G S f P U) (a b : ↥P → Fin n)
    (ends : ∀ i : ↥P, i.val = {a i,b i}) :
    Pairs G (Set.range f) (fun i : ↥P => U i.val) (fun i => f (a i)) (fun i => f (b i)) := by
  refine ⟨fun i => (routes.route _ i.property).conn, ?_, ?_⟩
  · intro i
    have ri := routes.route _ i.property
    ext v
    rw [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv, z, rfl⟩
      have m := (ri.ends z).mp hv
      rw [ends i, Finset.mem_insert, Finset.mem_singleton] at m
      exact m.imp (congrArg f) (congrArg f)
    · rintro (rfl | rfl)
      · exact ⟨(ri.ends _).mpr (by rw [ends i]; simp), _, rfl⟩
      · exact ⟨(ri.ends _).mpr (by rw [ends i]; simp), _, rfl⟩
  · intro i j ne
    exact routes.disjoint _ i.property _ j.property (Subtype.val_injective.ne ne)

/-- Even when the requested distance is zero, the two chord families
have disjoint supports on the rim by the matching condition. -/
lemma jump_unmarked {k l : ℕ} (leap : Bend.Leap P Q k l)
    (i : ↥Q) {z : Fin n} (hz : z ∈ i.val) : ¬ Bend.Marked P z := by
  rintro ⟨p,hp,hz'⟩
  have eq := leap.matching.unique (Finset.mem_union_left Q hp)
    (Finset.mem_union_right P i.property) hz' hz
  exact Finset.disjoint_left.mp leap.disjoint hp (eq.symm ▸ i.property)

/-- Orient columns arbitrarily, and orient each jump starting at the
designated major end. Pass both lower bounds from the leap to the
corresponding vertices in the realized society. -/
theorem input {k l : ℕ} (inj : Function.Injective f) (leap : Bend.Leap P Q k l)
    (routes : Ear.Routes G S f (P ∪ Q) U) :
    ∃ (p q : ↥P → V) (a b : ↥Q → V),
      Pairs G (Set.range f) (fun c : ↥P => U c.val) p q ∧
      Pairs G (Set.range f) (fun i : ↥Q => U i.val) a b ∧
      (∀ c : ↥P, ∀ i : ↥Q, Disjoint (U c.val) (U i.val)) ∧
      (∀ i, l ≤ d (bit P f) Finset.univ (a i) (b i)) ∧
      Pairwise (fun i j => l ≤ d (bit P f) Finset.univ (a i) (a j)) := by
  have left : P ⊆ P ∪ Q := Finset.subset_union_left
  have right : Q ⊆ P ∪ Q := Finset.subset_union_right
  have hp := leap.matching.mono left
  have hq := leap.matching.mono right
  choose p q _ pq using fun c : ↥P => Finset.card_eq_two.mp (hp.two _ c.property)
  obtain ⟨t,ht,sep⟩ := leap.major
  have ha (i : ↥Q) := ht _ i.property
  choose b hb ne using fun i : ↥Q => hq.other i.property (ha i)
  refine ⟨_, _, _, _, input_pairs (routes.mono left) p q pq,
    input_pairs (routes.mono right) (fun i => t i.val) b
      (fun i => hq.pair i.property (ha i) (hb i) (ne i)), ?_, ?_, ?_⟩
  · intro c i
    apply routes.disjoint _ (left c.property) _ (right i.property)
    exact fun eq => Finset.disjoint_left.mp leap.disjoint c.property (eq.symm ▸ i.property)
  · intro i
    rw [distance_all hp inj _ _ (jump_unmarked leap i (ha i)) (jump_unmarked leap i (hb i))]
    exact leap.long _ i.property _ (ha i) _ (hb i) (ne i)
  · intro i j ij
    rw [distance_all hp inj _ _ (jump_unmarked leap i (ha i)) (jump_unmarked leap j (ha j))]
    exact sep _ i.property _ j.property (Subtype.val_injective.ne ij)

#print axioms input_pairs
#print axioms jump_unmarked
#print axioms input

end GNRS.Augment
