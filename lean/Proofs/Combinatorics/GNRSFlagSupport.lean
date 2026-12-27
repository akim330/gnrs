import Proofs.Combinatorics.GNRSFlagPlane

/-!
# Euler bounds local to the vertices of a test graph

Start with a planar complement and turn on a set of edges supported
on a nonempty set K of old boundary components. Collapse those labels
to a single color. Every outside label still counts separately in the
Euler bound. After subtracting the unchanged components we get the
usual lower bound on the number of faces meeting the test graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open SimpleGraph

variable {W I : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  {R S : Set (Sym2 W)} {K : Set (D.boundary R)} {i j : I}

/-- S contains R and only uses additional edges with both ends
among the labels in K. -/
structure Test (R S : Set (Sym2 W)) (K : Set (D.boundary R)) : Prop where
  start : D.Plane R
  sub : R ⊆ S
  inside : S ⊆ G.edgeSet
  used : K.Nonempty
  ends : ∀ i, D.edge i ∈ S → D.edge i ∉ R → D.place R i ∈ K

/-- The new components with a visit to a tested vertex. -/
def touched (S : Set (Sym2 W)) (K : Set (D.boundary R)) : Set (D.boundary S) :=
  {z | ∃ x, D.place S x = z ∧ D.place R x ∈ K}

namespace Test
variable {D} (h : D.Test R S K)
include h

/-- Contract the support to one color only for counting. -/
lemma colors (o : D.boundary R) :
    D.Respects S (fun i => if D.place R i ∈ K then o else D.place R i) := by
  refine ⟨fun i => by rw [D.place_c],fun i => by rw [h.start.vertex],?_⟩
  intro i hi
  by_cases e : D.edge i ∈ R
  · rw [D.place_a e]
  · have opposite := h.ends (D.a i) (by simpa) (by simpa)
    rw [ite_eq_left opposite,ite_eq_left (h.ends i hi e)]

/-- A vertex outside the support stays in exactly the same place.
Here we only need that no such component splits. -/
lemma unchanged (out : D.place R i ∉ K) (eq : D.place R i = D.place R j) :
    D.place S i = D.place S j := by
  let f (x) := if D.place R x ∈ K then none else some (D.place S x)
  have m (x) : f (D.mate R x) = f x := by
    unfold f
    rw [D.place_mate]
    by_cases hit : D.place R x ∈ K
    · rw [ite_eq_left hit,ite_eq_left hit]
    have same : D.mate R x = D.mate S x := by
      by_cases e : D.edge x ∈ R
      · rw [D.mate_in e,D.mate_in (h.sub e)]
      have n : D.edge x ∉ S := fun k => hit (h.ends x k e)
      rw [D.mate_out e,D.mate_out n]
    rw [same,D.place_mate]
  have he := D.place_constant f m (fun x => by simp [f]) eq
  simpa only [f,← eq,ite_eq_right out,Option.some.injEq] using he

/-- Distinct old vertices, at least one outside the support,
remain distinct. -/
lemma separate (out : D.place R i ∉ K) (ne : D.place R i ≠ D.place R j) :
    D.place S i ≠ D.place S j := by
  obtain ⟨o,ho⟩ := h.used
  intro he
  have same := (h.colors o).same he
  rw [ite_eq_right out] at same
  split at same
  · exact out (same.symm ▸ ho)
  · exact ne same

variable [Finite I]

/-- There are no more untouched components at the end than there
were vertices off the support at the start. -/
lemma untouched : (D.touched S K)ᶜ.ncard ≤ Kᶜ.ncard := by
  choose rep hrep using D.place_onto S
  have out (z) (hz : z ∈ (D.touched S K)ᶜ) : D.place R (rep z) ∉ K :=
    fun a => hz ⟨_,hrep z,a⟩
  apply Set.ncard_le_ncard_of_injOn (fun z => D.place R (rep z)) out
  intro x hx y _ he
  exact (hrep x).symm.trans ((h.unchanged (out _ hx) he).trans (hrep y))

variable [Finite W]

/-- The Euler inequality before removing the untouched components. -/
lemma count (gc : G.Connected) :
    S.ncard + Nat.card (D.boundary R) + 2 ≤
      R.ncard + Nat.card (D.boundary S) + 2*K.ncard := by
  obtain ⟨o,ho⟩ := h.used
  let f (i) := if D.place R i ∈ K then o else D.place R i
  have eq : Set.range f = insert o Kᶜ := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      unfold f
      split
      · exact .inl rfl
      · exact .inr (by assumption)
    · obtain ⟨i,rfl⟩ := D.place_onto R x
      rintro (e | hx)
      · exact ⟨i,by simp [f,e,ho]⟩
      · exact ⟨i,ite_eq_right hx⟩
  have h₁ := D.euler_bound gc h.inside (show D.Respects S f from h.colors o)
  rw [eq,Set.ncard_insert_of_notMem (show o ∉ Kᶜ from fun h => h ho)] at h₁
  have h₂ := h.start.euler
  have h₃ := Set.ncard_compl_add_ncard K
  omega

/-- The test graph on K has at least two more faces than its
number of edges minus its number of vertices. -/
theorem faces (gc : G.Connected) :
    (S \ R).ncard + 2 ≤ K.ncard + (D.touched S K).ncard := by
  have h₁ := h.count gc
  have h₂ := h.untouched
  have h₃ := Set.ncard_compl_add_ncard K
  have h₄ := Set.ncard_compl_add_ncard (D.touched S K)
  have h₅ := Set.ncard_sdiff_add_ncard_of_subset h.sub
  omega

end Test

#print axioms Test
#print axioms Test.colors
#print axioms Test.unchanged
#print axioms Test.separate
#print axioms Test.untouched
#print axioms Test.count
#print axioms Test.faces

end GNRS.Vortex.FlagMap
