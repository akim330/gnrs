import Proofs.Combinatorics.GNRSEarThread

/-!
# Packing indexed paths into an endpoint matching

Disjointness identifies a path by either endpoint. This supplies
both the cardinality of the unordered matching and the inverse map
needed to assign a private reserve to each chord.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Set

variable {V I : Type*} {G : SimpleGraph V} {S : Set V} {n : ℕ}
    {f : Fin n → V} {a b : I → Fin n} {U : I → Set V}

/-- An indexed list of routes with disjoint supports. -/
structure Draft (G : SimpleGraph V) (S : Set V) (f : Fin n → V)
    (a b : I → Fin n) (U : I → Set V) : Prop where
  ne : ∀ i, a i ≠ b i
  path : ∀ i, Route G S f {a i,b i} (U i)
  apart : ∀ i j, i ≠ j → Disjoint (U i) (U j)

/-- The chords of the draft as a finite family. -/
def chords [Fintype I] (a b : I → Fin n) : Bend.Family n :=
  Finset.univ.image (fun i => {a i,b i})

lemma mem_chords [Fintype I] {p : Bend.Chord n} :
    p ∈ chords a b ↔ ∃ i, ({a i,b i} : Bend.Chord n) = p := by
  simp [chords]

namespace Draft

variable (h : Draft G S f a b U)
include h

lemma unique {i j : I} {z : Fin n} (hi : z ∈ ({a i,b i} : Bend.Chord n))
    (hj : z ∈ ({a j,b j} : Bend.Chord n)) : i = j :=
  by_contra fun ne => Set.disjoint_left.mp (h.apart i j ne)
    (((h.path i).ends z).mpr hi) (((h.path j).ends z).mpr hj)

lemma injective : Function.Injective a :=
  fun i j e => h.unique (z := a i) (by simp) (by simp [e])

lemma injective_pair : Function.Injective (fun i => ({a i,b i} : Bend.Chord n)) := by
  intro i j e
  dsimp only at e
  exact h.unique (z := a i) (by simp) (by rw [← e]; simp)

variable [Fintype I]

lemma card : (chords a b).card = Fintype.card I :=
  (Finset.card_image_of_injective _ h.injective_pair).trans Finset.card_univ

lemma matching : Bend.Matching (chords a b) := by
  constructor
  · intro p hp
    obtain ⟨i,rfl⟩ := mem_chords.mp hp
    exact Finset.card_eq_two.mpr ⟨a i,b i,h.ne i,rfl⟩
  intro p q hp hq z zp zq
  obtain ⟨i,rfl⟩ := mem_chords.mp hp
  obtain ⟨j,rfl⟩ := mem_chords.mp hq
  rw [h.unique zp zq]

lemma realize : ∃ W, Routes G S f (chords a b) W := by
  have old (p) (hp : p ∈ chords a b) :
      ∃ A, ∃ i, ({a i,b i} : Bend.Chord n) = p ∧ U i = A := by
    obtain ⟨i,rfl⟩ := mem_chords.mp hp
    exact ⟨_,i,rfl,rfl⟩
  choose! W witness using old
  refine ⟨W,?_,?_⟩
  · intro p hp
    obtain ⟨i,e,v⟩ := witness p hp
    rw [← v,← e]
    exact h.path i
  intro p hp q hq ne
  obtain ⟨i,e,v⟩ := witness p hp
  obtain ⟨j,e',v'⟩ := witness q hq
  rw [← v,← v']
  apply h.apart
  rintro rfl
  exact ne (e.symm.trans e')

lemma marked {z : Fin n} (hz : f z ∈ ⋃ i, U i) : Bend.Marked (chords a b) z := by
  obtain ⟨i,m⟩ := Set.mem_iUnion.mp hz
  exact ⟨_,mem_chords.mpr ⟨i,rfl⟩,((h.path i).ends z).mp m⟩

lemma banks {s t : Fin n} (cuts : ∀ i, Bend.Split s t (a i) (b i)) :
    Bend.Banks (chords a b) s t := by
  intro p hp x hx y hy ne
  obtain ⟨i,rfl⟩ := mem_chords.mp hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (ne rfl).elim
  · exact cuts i
  · exact (cuts i).reverse (h.ne i)
  exact (ne rfl).elim

lemma crooked {s t : Fin n} (cuts : ∀ i, Bend.Split s t (a i) (b i))
    (inside : ∀ i, ∃ z, f z ∈ ⋃ i, U i ∧ Bend.Between (a i) z (b i))
    (outside : ∀ i, ∃ z, f z ∈ ⋃ i, U i ∧ Bend.Between (b i) z (a i)) :
    Crooked G S f (Fintype.card I) := by
  obtain ⟨W,r⟩ := h.realize
  refine ⟨_,W,⟨h.matching,⟨s,t,h.banks cuts⟩,?_⟩,h.card,r⟩
  intro p hp x hx y hy ne
  obtain ⟨i,rfl⟩ := mem_chords.mp hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (ne rfl).elim
  · obtain ⟨z,m,c⟩ := inside i
    exact ⟨z,h.marked m,c⟩
  · obtain ⟨z,m,c⟩ := outside i
    exact ⟨z,h.marked m,c⟩
  exact (ne rfl).elim

end Draft

#print axioms Draft
#print axioms chords
#print axioms mem_chords
#print axioms Draft.unique
#print axioms Draft.injective
#print axioms Draft.injective_pair
#print axioms Draft.card
#print axioms Draft.matching
#print axioms Draft.realize
#print axioms Draft.marked
#print axioms Draft.banks
#print axioms Draft.crooked
end GNRS.Ear
