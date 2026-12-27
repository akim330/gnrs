import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-!
# Flags of a cellular graph

For the tree and cotree argument in `sub:cut` of
`Papers/gnrs-article.tex`, record incidences by four flags per
edge. A flag specifies an endpoint and one side. The involutions
change the endpoint, side or edge, respectively. This convention
works unchanged for twists. The equal-tail relation includes the
connectedness of the link at each nonisolated vertex.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Relation

variable {W I : Type*} {G : SimpleGraph W}

/-- Local incidences of a drawing with no loops or parallel edges
in the primal graph. Distinct flags may belong to the same face. -/
structure FlagMap (G : SimpleGraph W) (I : Type*) where
  /-- Along one side of an edge to the opposite endpoint. -/
  a : Equiv.Perm I
  /-- Across an edge at a fixed endpoint. -/
  b : Equiv.Perm I
  /-- Across a corner between consecutive edges. -/
  c : Equiv.Perm I
  aa : Function.Involutive a
  bb : Function.Involutive b
  cc : Function.Involutive c
  ab : ∀ i, a (b i) = b (a i)
  fa : ∀ i, a i ≠ i
  fb : ∀ i, b i ≠ i
  fc : ∀ i, c i ≠ i
  /-- The endpoint specified by the flag. -/
  tail : I → W
  adj : ∀ i, G.Adj (tail i) (tail (a i))
  onto : ∀ x y, G.Adj x y → ∃ i, tail i = x ∧ tail (a i) = y
  /-- There are just two flags for each directed edge. -/
  pair : ∀ i j, tail i = tail j → tail (a i) = tail (a j) → j = i ∨ j = b i
  /-- The flags at a given vertex form a single orbit. -/
  vertex : ∀ i j, tail i = tail j ↔ EqvGen (fun u v => b u = v ∨ c u = v) i j

namespace FlagMap

variable (D : FlagMap G I) {i j : I}

/-- The underlying unoriented primal edge. -/
def edge (i : I) : Sym2 W := s(D.tail i, D.tail (D.a i))

lemma edge_mem (i : I) : D.edge i ∈ G.edgeSet := D.adj i

@[simp] lemma tail_b (i : I) : D.tail (D.b i) = D.tail i :=
  ((D.vertex _ _).mpr (.rel _ _ (.inl rfl))).symm

@[simp] lemma tail_c (i : I) : D.tail (D.c i) = D.tail i :=
  ((D.vertex _ _).mpr (.rel _ _ (.inr rfl))).symm

@[simp] lemma edge_a (i : I) : D.edge (D.a i) = D.edge i := by
  unfold edge
  rw [D.aa, Sym2.eq_swap]

@[simp] lemma edge_b (i : I) : D.edge (D.b i) = D.edge i := by
  unfold edge
  rw [D.ab, D.tail_b, D.tail_b]

/-- The two endpoint choices and two side choices exhaust each
primal edge. -/
lemma same_edge (h : D.edge i = D.edge j) :
    j = i ∨ j = D.b i ∨ j = D.a i ∨ j = D.b (D.a i) := by
  rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact (D.pair i j hx hy).imp_right Or.inl
  · exact .inr (.inr (D.pair (D.a i) j hx (by rw [D.aa]; exact hy)))

lemma flags_of_mem {e : Sym2 W} (h : e ∈ G.edgeSet) : ∃ i, D.edge i = e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨i, hx, hy⟩ := D.onto x y h
    exact ⟨i, by rw [edge, hx, hy]⟩

/-- One can move along a side or across a corner of the current
face. Crossing an edge is also permitted if it belongs to S. -/
def Step (S : Set (Sym2 W)) (i j : I) : Prop :=
  D.a i = j ∨ D.c i = j ∨ D.b i = j ∧ D.edge i ∈ S

/-- Connectivity of faces after allowing the edge crossings in S. -/
def dual (S : Set (Sym2 W)) : I → I → Prop := EqvGen (D.Step S)

/-- Initial faces correspond to the empty set of crossed edges. -/
def faces (S : Set (Sym2 W)) := Quot (D.Step S)

/-- The face class of an individual flag. -/
def face (S : Set (Sym2 W)) (i : I) : D.faces S := Quot.mk (D.Step S) i

variable {S : Set (Sym2 W)}

lemma face_eq : D.face S i = D.face S j ↔ D.dual S i j :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

instance [Finite I] : Finite (D.faces S) := by
  unfold faces
  infer_instance

/-- An ordered list of flags witnessing successive mergers of two
distinct classes of current faces. -/
inductive Joins : Set (Sym2 W) → List I → Prop
  | nil (S : Set (Sym2 W)) : Joins S []
  | cons {S : Set (Sym2 W)} {i : I} {L : List I}
      (hne : ¬ D.dual S i (D.b i)) (next : Joins (insert (D.edge i) S) L) :
      Joins S (i :: L)

#print axioms edge_mem
#print axioms tail_b
#print axioms tail_c
#print axioms edge_a
#print axioms edge_b
#print axioms same_edge
#print axioms flags_of_mem
#print axioms face_eq

end FlagMap
end GNRS.Vortex
