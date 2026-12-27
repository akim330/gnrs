import Proofs.Combinatorics.GNRSGridInterfaces

/-!
# Avoiding the paths heavily used by other linkages

Each ordered pair of labels forbids at most `b` labels for a third
position. There is no uniformity assumption on the forbidden sets.
If every assignment fails, record a witness triple and an index in
a list of length `b+1`. This frees the third coordinate for arbitrary
data and gives an injection forbidden by the cardinality bound.
-/

namespace GNRS.Grid
open Finset Function

variable {I : Type*} [Fintype I] {a b : ℕ}

/-- Enumerate a small set together with a distinguished label.
The extra entry will force distinct positions to get distinct labels. -/
private lemma enumerate (x : Fin a) (s : Finset (Fin a)) (h : s.card ≤ b) :
    ∃ d : Fin (b + 1) → Fin a, ∀ z ∈ insert x s, ∃ c, d c = z := by
  have le : Fintype.card ↥(insert x s) ≤ Fintype.card (Fin (b + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (card_insert_le x s).trans (Nat.add_le_add_right h 1)
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le le
  refine ⟨extend e Subtype.val (fun _ => x),fun z hz => ⟨e ⟨z,hz⟩,?_⟩⟩
  exact e.injective.extend_apply _ _ _

/-- The third entry of an offending triple can be recovered from
the first two entries and the index in their list. -/
private lemma room (I : Type*) [Fintype I]
    (size : Fintype.card I ^ 3 * b < a) (d : Fin a → Fin a → Fin b → Fin a) :
    ∃ f : I → Fin a, ∀ i j k, i ≠ k → j ≠ k → ∀ c, d (f i) (f j) c ≠ f k := by
  classical
  by_contra! h
  choose i j k hi hj c he using h
  let code (p : (I → Fin a) × Fin a) : (I → Fin a) × (I × I × I) × Fin b :=
    (update p.1 (k p.1) p.2, (i p.1, j p.1, k p.1), c p.1)
  -- A left inverse reads the stored data and puts back the overwritten label.
  let read (p : (I → Fin a) × (I × I × I) × Fin b) : (I → Fin a) × Fin a :=
    (update p.1 p.2.1.2.2 (d (p.1 p.2.1.1) (p.1 p.2.1.2.1) p.2.2), p.1 p.2.1.2.2)
  have inv : LeftInverse read code := by
    rintro ⟨f,z⟩
    simp only [read, code, update_of_ne (hi f), update_of_ne (hj f), he f,
      update_idem, update_eq_self, update_self]
  have le := Fintype.card_le_of_injective code inv.injective
  simp only [Fintype.card_prod, Fintype.card_fin, ← mul_assoc] at le
  have pos : 0 < Fintype.card (I → Fin a) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, Nat.zero_le _ |>.trans_lt size⟩⟩
  apply (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_left size pos))
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using le

/-- Select distinct labels so the forbidden list of any ordered pair
misses all other selected labels. The two positions in the pair may
coincide. This includes the cases of zero or one position. -/
theorem free_choice (I : Type*) [Fintype I] (F : Fin a → Fin a → Finset (Fin a))
    (small : ∀ x y, (F x y).card ≤ b) (size : Fintype.card I ^ 3 * (b+1) < a) :
    ∃ f : I ↪ Fin a, ∀ i j k, i ≠ k → j ≠ k → f k ∉ F (f i) (f j) := by
  choose d hd using fun x y => enumerate x (F x y) (small x y)
  obtain ⟨f,hf⟩ := room I size d
  have avoids (i j k : I) (ik : i ≠ k) (jk : j ≠ k) :
      f k ∉ insert (f i) (F (f i) (f j)) := by
    intro hk
    obtain ⟨c,eq⟩ := hd (f i) (f j) (f k) hk
    exact hf i j k ik jk c eq
  have inj : Injective f := by
    intro i k eq
    exact of_not_not fun ne => avoids i i k ne ne (mem_insert.mpr (Or.inl eq.symm))
  exact ⟨⟨f,inj⟩,fun i j k ik jk hk => avoids i j k ik jk (mem_insert_of_mem hk)⟩

#print axioms enumerate
#print axioms room
#print axioms free_choice
end GNRS.Grid
