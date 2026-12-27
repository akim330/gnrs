import Proofs.Combinatorics.GNRSWidthColor
import Proofs.Combinatorics.GNRSChopLaw

/-!
# Connected covers of bounded-treewidth graphs

Use all the words of the finite Klein–Plotkin–Rao family at once.
Each word partitions the vertices into connected pieces. At every
center some word keeps the entire desired ball, so the union is a
cover with multiplicity at most the number of words. We use the
excluded-clique consequence of the supplied decomposition, avoiding
any external cover theorem.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open SimpleGraph Problem Assembly Chop Finset

variable {V : Type*} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {R : ℝ}

/-- One bound for multiplicity and weak diameter factor. -/
def coverBound (k : ℕ) : ℕ :=
  8 * ((k + 1 + 1) * (24 * (k + 1) + 24)) + Fintype.card (Word (k + 1))

theorem cover_large (k : ℕ) : 8 * factor (k + 1) ≤ coverBound k := by
  unfold coverBound factor
  push_cast
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem cover_pos (k : ℕ) : 1 ≤ (coverBound k : ℝ) := by
  linarith only [cover_large k, factor_ge (k + 1)]

/-- A properly colored family at one scale. The color conflict
condition applies even to disjoint cells meeting the same bag. -/
structure Cover (T : Decomposition G n) (d : V → V → ℝ) (k : ℕ) (R : ℝ) where
  cells : Finset (Set V)
  color : Set V → ℕ
  center : Set V → V
  mem : ∀ C ∈ cells, center C ∈ C
  conn : ∀ C ∈ cells, (G.induce C).Connected
  diam : ∀ C ∈ cells, ∀ x ∈ C, ∀ y ∈ C, d x y ≤ coverBound k * R
  pad : ∀ x, ∃ C ∈ cells, ∀ y, d x y ≤ R → y ∈ C
  many : ∀ x, (cells.filter (fun C => x ∈ C)).card ≤ coverBound k
  bounded : ∀ C ∈ cells, color C ≤ k * coverBound k
  proper : ∀ C ∈ cells, ∀ D ∈ cells, ∀ i, T.Hits C i → T.Hits D i → color C = color D → C = D

/-- A connected cover at every positive scale. The bound is chosen
before the decomposition, edge lengths, and scale. -/
theorem connected_cover [Fintype V] (gc : G.Connected) (hl : Lengths G l)
    (small : ∀ i, (T.bag i).ncard ≤ k) (hr : 0 < R) :
    Nonempty (Cover T (distance G l) k R) := by
  let _ := hl.metric gc
  have realized : Realized G := realized_of_distance gc (hl.reduce_eq gc)
  let r := 8 * R
  have pos : 0 < r := by unfold r; positivity
  have short : Chop.Short (prune G r) r := fun _ _ e => e.2
  obtain ⟨B, mem, stable, conn, diam, pad⟩ :=
    short_pieces short pos (prune_excludes r (T.excludes small))
  let I := (Word (k + 1) × V)
  let S := (univ : Finset I).image (fun p => B p.1 p.2)
  have seen (w) (x) : B w x ∈ S := mem_image_of_mem _ (mem_univ ((w,x) : I))
  have linked (C) (hC : C ∈ S) : (G.induce C).Connected := by
    obtain ⟨⟨w, x⟩, _, rfl⟩ := mem_image.mp hC
    apply (conn w x).mono
    intro a b e
    exact e.1
  have many (x) : (S.filter (fun C => x ∈ C)).card ≤ coverBound k := by
    have sub : S.filter (fun C => x ∈ C) ⊆ univ.image (fun w => B w x) := by
      intro C h
      obtain ⟨hc, hx⟩ := mem_filter.mp h
      obtain ⟨⟨w, y⟩, _, rfl⟩ := mem_image.mp hc
      exact mem_image.mpr ⟨w, mem_univ _, (stable w y x hx).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by
      rw [card_univ]; exact Nat.le_add_left _ _))
  obtain ⟨χ, hχ, proper⟩ := color_sets small linked many
  have pick (C : Set V) : ∃ z, C ∈ S → z ∈ C := by
    by_cases h : C ∈ S
    · obtain ⟨z, hz⟩ := (linked _ h).nonempty
      exact ⟨z, fun _ => hz⟩
    · exact ⟨gc.nonempty.some, fun e => (h e).elim⟩
  choose center hc using pick
  refine ⟨S, χ, center, hc, linked, ?_, ?_, many, hχ, proper⟩
  · intro C hC x hx y hy
    obtain ⟨⟨w, z⟩, _, rfl⟩ := mem_image.mp hC
    have bound := diam w x y (by rw [← stable w z x hx]; exact hy)
    change dist x y ≤ _
    unfold r at bound
    linarith only [bound, mul_le_mul_of_nonneg_right (cover_large k) hr.le]
  · intro x
    obtain ⟨w, hw⟩ := pad x
    refine ⟨B w x, seen _ _, fun y h => ?_⟩
    change dist x y ≤ R at h
    apply hw _ _ ((realized x y).prune_short (by unfold r; linarith only [hr, h]))
    unfold r
    linarith only [h]

#print axioms cover_large
#print axioms cover_pos
#print axioms Cover
#print axioms connected_cover

end GNRS.Width
