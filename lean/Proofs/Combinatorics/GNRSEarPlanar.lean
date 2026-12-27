import Proofs.Combinatorics.GNRSEarHigh
import Mathlib.Data.Finset.Sort

/-!
# Sorting the planar subfamily

Sort by the positions in the initial segment. Planarity and
disjointness force the reverse order on the final segment.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {n t k m d : ℕ} {f : Fin n → V}
  {a b : Fin d → Fin n} {U : Fin d → Set V} {M : Bend.Family n}

lemma Draft.select (h : Draft G S f a b U) (sub : M ⊆ chords a b) (card : M.card = m) :
    ∃ e : Fin m → Fin d, StrictMono (fun i => a (e i)) ∧
      ∀ i, ({a (e i),b (e i)} : Bend.Chord n) ∈ M := by
  let J := Finset.univ.filter (fun i => ({a i,b i} : Bend.Chord n) ∈ M)
  have image : J.image (fun i => ({a i,b i} : Bend.Chord n)) = M := by
    ext p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,m,rfl⟩
      exact (Finset.mem_filter.mp m).2
    intro hp
    obtain ⟨i,rfl⟩ := mem_chords.mp (sub hp)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
  have count : (J.image a).card = m := by
    rw [Finset.card_image_of_injective _ h.injective,
      ← Finset.card_image_of_injective J h.injective_pair,image,card]
  let g := (J.image a).orderEmbOfFin count
  have exists_index (i : Fin m) : ∃ j ∈ J, a j = g i :=
    Finset.mem_image.mp ((J.image a).orderEmbOfFin_mem count i)
  choose e mem eq using exists_index
  refine ⟨e,?_,fun i => (Finset.mem_filter.mp (mem i)).2⟩
  intro i j lt
  dsimp only
  rw [eq,eq]
  exact g.strictMono lt

lemma Draft.reverse_order (h : Draft G S f a b U)
    (left : ∀ i, (a i).val < t) (right : ∀ i, t ≤ (b i).val)
    (planar : Bend.Planar M) {i j : Fin d}
    (hi : ({a i,b i} : Bend.Chord n) ∈ M) (hj : ({a j,b j} : Bend.Chord n) ∈ M)
    (o : a i < a j) : b j < b i := by
  have ne : b i ≠ b j := by
    intro e
    have k : i = j := h.unique (z := b i) (by simp) (by simp [e])
    exact o.ne (congrArg a k)
  by_contra bad
  have ai := left i
  have aj := left j
  have bi := right i
  have bj := right j
  exact planar _ hi (a i) (by simp) (b i) (by simp) _ hj (a j) (by simp)
    (b j) (by simp) (by unfold Bend.Between; omega) (by unfold Bend.Between; omega)

theorem ordered (inj : Function.Injective f) (inside : Set.range f ⊆ S)
    (hk : 4 ≤ k) (hm : 1 ≤ m) (size : m + k - 2 ≤ d)
    (absent : ¬ Crooked G S f k)
    (bad : ¬ Depth.Bounded (Steiner.internal G S) f d) :
    ∃ (t : ℕ) (a b : Fin m → Fin n) (U : Fin m → Set V), Draft G S f a b U ∧
      (∀ i, (a i).val < t) ∧ (∀ i, t ≤ (b i).val) ∧ StrictMono a ∧ StrictAnti b := by
  obtain ⟨t,a,b,U,r,left,right,M,sub,card,planar⟩ := high inj inside hk hm size absent bad
  obtain ⟨e,mono,entry⟩ := r.select sub card
  have inj' : Function.Injective e := fun i j h => mono.injective (congrArg a h)
  exact ⟨t,fun i => a (e i),fun i => b (e i),fun i => U (e i),
    ⟨fun _ => r.ne _,fun _ => r.path _,fun i j ne => r.apart _ _ (fun m => ne (inj' m))⟩,
    fun _ => left _,fun _ => right _,mono,fun i j lt =>
      r.reverse_order left right planar (entry i) (entry j) (mono lt)⟩

#print axioms Draft.select
#print axioms Draft.reverse_order
#print axioms ordered
end GNRS.Ear
