import Proofs.Combinatorics.GNRSWidthDictionary
import Mathlib.Combinatorics.Pigeonhole

/-!
# Coding potential reversals by one rank per reference pair

The sorted list is represented by a finite set of thresholds.
The number of thresholds strictly below a scalar determines all
the strict comparisons with that set, including the boundary
case of a tie. Only the two shifted thresholds are needed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {A B : Set V} {π : V → V} {D : V → V → ℝ}
  {H R U W : V → ℝ} {p q v w : V} {k m n : ℕ}
  {M β φ ℓ η : ℝ}

/-- One reference list for each orientation of an anchor pair. -/
abbrev Book (B : Set V) (π : V → V) (D : V → V → ℝ) (H : V → ℝ)
    (ℓ η : ℝ) (m n : ℕ) := ∀ v w, Entry B π D H v w ℓ η m n

theorem Station.book [Finite V] (S : Station D H R A B π k m M β)
    (P : Resolution M β φ ℓ η n) : Nonempty (Book B π D H ℓ η m n) := by
  have each (v w : V) : Nonempty (Entry B π D H v w ℓ η m n) := by
    by_cases hv : v ∈ A
    · exact S.dictionary P hv w
    · refine ⟨∅, ∅, by simp, by simp, ?_⟩
      intro p hp _ _ pv
      exact (hv (pv ▸ S.anchor _ hp)).elim
  exact ⟨fun v w => Classical.choice (each v w)⟩

/-- One more than the upper bound on each number of thresholds. -/
def rankCount (m n : ℕ) := 2 * (levelCount m n * levelCount m n) + 1

/-- Number of records, polynomial in the number of intermediate scales. -/
def recordCount (k m n : ℕ) :=
  rankCount m n ^ (k * (k * (refCount m * refCount m)))

/-- Ranking by strict comparisons. -/
def rankAt (s : Finset ℝ) (x : ℝ) : ℕ := (s.filter (· < x)).card

theorem rankAt_iff {s : Finset ℝ} {x y z : ℝ} (e : rankAt s x = rankAt s y)
    (hz : z ∈ s) : z < x ↔ z < y := by
  have sub {u v : ℝ} (le : u ≤ v) : s.filter (· < u) ⊆ s.filter (· < v) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans_le le⟩
  have eq : s.filter (· < x) = s.filter (· < y) := by
    rcases le_total x y with le | le
    · exact eq_of_subset_of_card_le (sub le) e.ge
    · exact (eq_of_subset_of_card_le (sub le) e.le).symm
  have test : z ∈ s.filter (· < x) ↔ z ∈ s.filter (· < y) := by rw [eq]
  simpa only [mem_filter, hz, true_and] using test

namespace Book
variable [Fintype V] (E : Book B π D H ℓ η m n)

/-- Anchor pair and one field reference per side. -/
def axes (A : Set V) : Finset (V × V × V × V) :=
  A.toFinset.biUnion fun v => A.toFinset.biUnion fun w =>
    ((E v w).refs.toFinset ×ˢ (E w v).refs.toFinset).image fun r => (v,w,r)

theorem axes_mem (hv : v ∈ A) (hw : w ∈ A)
    {r s : V} (hr : r ∈ (E v w).refs) (hs : s ∈ (E w v).refs) :
    (v,w,r,s) ∈ E.axes A :=
  mem_biUnion.mpr ⟨v, Set.mem_toFinset.mpr hv,
    mem_biUnion.mpr ⟨w, Set.mem_toFinset.mpr hw, mem_image.mpr
      ⟨(r,s), mem_product.mpr ⟨Set.mem_toFinset.mpr hr, Set.mem_toFinset.mpr hs⟩, rfl⟩⟩⟩

theorem axes_count (size : A.ncard ≤ k) :
    (E.axes A).card ≤ k * (k * (refCount m * refCount m)) := by
  rw [Set.ncard_eq_toFinset_card'] at size
  apply le_trans _ (Nat.mul_le_mul_right _ size)
  apply card_biUnion_le_card_mul
  intro v _
  apply le_trans _ (Nat.mul_le_mul_right _ size)
  apply card_biUnion_le_card_mul
  intro w _
  apply card_image_le.trans
  rw [card_product, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
  exact Nat.mul_le_mul (E v w).few (E w v).few

/-- Two translates for each possible difference of approximated
unperturbed heights. -/
def cuts (v w : V) : Finset ℝ :=
  let Q := (E v w).points.toFinset ×ˢ (E w v).points.toFinset
  Q.image (fun r => H r.2 - H r.1 - η * D v w / 3) ∪
    Q.image (fun r => H r.2 - H r.1 + η * D v w / 3)

theorem cuts_count (v w : V) : (E.cuts v w).card < rankCount m n := by
  let Q := (E v w).points.toFinset ×ˢ (E w v).points.toFinset
  have bound : Q.card ≤ levelCount m n * levelCount m n := by
    rw [show Q.card = _ from card_product _ _, ← Set.ncard_eq_toFinset_card',
      ← Set.ncard_eq_toFinset_card']
    exact Nat.mul_le_mul (E v w).count (E w v).count
  unfold cuts rankCount
  rw [two_mul]
  apply Nat.lt_succ_of_le
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans bound)
    (card_image_le.trans bound))

/-- Store only the rank of each scalar field difference. -/
def code (A : Set V) (U : V → ℝ) : E.axes A → Fin (rankCount m n) :=
  fun j => ⟨rankAt (E.cuts j.val.1 j.val.2.1)
    ((U j.val.2.2.1 - H j.val.2.2.1) - (U j.val.2.2.2 - H j.val.2.2.2)),
    (card_filter_le _ _).trans_lt (E.cuts_count _ _)⟩

theorem code_count (size : A.ncard ≤ k) :
    Fintype.card (E.axes A → Fin (rankCount m n)) ≤ recordCount k m n := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (E.axes_count size)

theorem same (eq : E.code A U = E.code A W) (hv : v ∈ A) (hw : w ∈ A)
    {r s : V} (hr : r ∈ (E v w).refs) (hs : s ∈ (E w v).refs)
    {t : ℝ} (ht : t ∈ E.cuts v w) :
    (t < (U r - H r) - (U s - H s) ↔ t < (W r - H r) - (W s - H s)) := by
  have e := congrArg Fin.val (congrFun eq ⟨(v,w,r,s), E.axes_mem hv hw hr hs⟩)
  exact rankAt_iff e ht

#print axioms Station.book
#print axioms rankAt_iff
#print axioms axes_mem
#print axioms axes_count
#print axioms cuts_count
#print axioms code_count
#print axioms same

end Book
end GNRS.Width
