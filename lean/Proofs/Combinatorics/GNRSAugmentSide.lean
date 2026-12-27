import Proofs.Combinatorics.GNRSAugmentPartition
import Proofs.Combinatorics.GNRSChordTarget

/-!
# Separation by the columns of the actual rim

For an unoriented two-element chord use the open interval from its
smaller to its larger endpoint in the linear presentation of the rim.
Away from the two endpoints, membership distinguishes the complementary
open arcs. Exchanging the roles of the chord and the queried pair leaves
alternation unchanged, giving the distance of KTW Definition 6.1.
-/

noncomputable section
namespace GNRS.Augment
open Bend Finset
open scoped Classical

variable {V : Type*} {n : ℕ} {P : Family n} {f : Fin n → V}
    {p : Bend.Chord n} {u v : Fin n}

/-- The cut in the linear order chooses one of a chord's two open arcs.
The same orientation works after arbitrary column deletions. -/
def inner (p : Bend.Chord n) (z : Fin n) : Prop :=
  ∃ a ∈ p, ∃ b ∈ p, a < z ∧ z < b

/-- On the terminal image, read membership in the chosen arc.
Entries away from the rim are immaterial and set to false. -/
def bit (P : Family n) (f : Fin n → V) (p : ↥P) (v : V) : Bool :=
  decide (∃ z, f z = v ∧ inner p.val z)

lemma bit_at (inj : Function.Injective f) (p : ↥P) (z : Fin n) :
    bit P f p (f z) = decide (inner p.val z) := by
  simp only [bit,inj.eq_iff,exists_eq_left]

/-- A sorted pair contributes exactly its bounded open interval. -/
lemma inner_pair {a b z : Fin n} (ab : a < b) :
    inner {a,b} z ↔ a < z ∧ z < b := by
  simp [inner]
  omega

/-- Reading the endpoints in the other order chooses the same set
of separating chords. -/
lemma separates_symm : Separates p u v ↔ Separates p v u := by
  constructor <;> rintro ⟨a,ha,b,hb,l,r⟩ <;> exact ⟨b,hb,a,ha,r,l⟩

/-- With both pairs sorted, crossing means exactly one of the chord
ends lies between the queried positions. -/
lemma opposite_sorted {a b : Fin n} (ab : a < b) (uv : u ≤ v)
    (hu : u ∉ ({a,b} : Bend.Chord n)) (hv : v ∉ ({a,b} : Bend.Chord n)) :
    (¬ (inner {a,b} u ↔ inner {a,b} v)) ↔ Separates {a,b} u v := by
  have fwd (z : Fin n) : Between u z v ↔ u < z ∧ z < v := by
    unfold Between
    omega
  have back (z : Fin n) : Between v z u ↔ u < v ∧ (z < u ∨ v < z) := by
    unfold Between
    omega
  rw [inner_pair ab,inner_pair ab]
  simp [Separates,fwd,back] at hu hv ⊢
  omega

/-- Alternation is symmetric for unordered pairs. Neither queried site
is a chord endpoint, but the two sites may coincide. -/
theorem opposite (two : p.card = 2) (hu : u ∉ p) (hv : v ∉ p) :
    (¬ (inner p u ↔ inner p v)) ↔ Separates p u v := by
  obtain ⟨a,b,ab,rfl⟩ : ∃ a b, a < b ∧ p = {a,b} := by
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨a,b,lt,rfl⟩
    exact ⟨b,a,gt,pair_comm _ _⟩
  rcases le_total u v with le | ge
  · exact opposite_sorted ab le hu hv
  exact (not_congr iff_comm).trans ((opposite_sorted ab ge hv hu).trans separates_symm)

/-- Count the very same separating members using subtype indices in
the old family or actual chords in the thinned family. No condition on
discarded chord endpoints is required. -/
theorem distance_sub (hm : Matching P) (inj : Function.Injective f)
    (K : Finset ↥P) (u v : Fin n)
    (fu : ¬ Marked (K.image Subtype.val) u)
    (fv : ¬ Marked (K.image Subtype.val) v) :
    d (bit P f) K (f u) (f v) = leapDistance (K.image Subtype.val) u v := by
  rw [d,leapDistance,filter_image,card_image_of_injective _ Subtype.val_injective]
  congr 1
  apply filter_congr
  intro p hp
  have mem : p.val ∈ K.image Subtype.val := mem_image_of_mem _ hp
  simp only [bit_at inj,ne_eq,decide_eq_decide]
  exact opposite (hm.two _ p.property) (fun h => fu ⟨_,mem,h⟩) (fun h => fv ⟨_,mem,h⟩)

/-- The original, unthinned family of columns. -/
theorem distance_all (hm : Matching P) (inj : Function.Injective f)
    (u v : Fin n) (fu : ¬ Marked P u) (fv : ¬ Marked P v) :
    d (bit P f) univ (f u) (f v) = leapDistance P u v := by
  have eq : (univ : Finset ↥P).image Subtype.val = P := by ext; simp
  have h := distance_sub hm inj univ u v (by rwa [eq]) (by rwa [eq])
  rwa [eq] at h

#print axioms inner
#print axioms bit
#print axioms bit_at
#print axioms inner_pair
#print axioms separates_symm
#print axioms opposite_sorted
#print axioms opposite
#print axioms distance_sub
#print axioms distance_all

end GNRS.Augment
