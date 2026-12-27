import Proofs.Combinatorics.GNRSPolygonTree
import Proofs.Combinatorics.GNRSAssemblyMetric

/-!
# Replacing positions in a perimeter decomposition by vortex bags

The vertices of each new bag are the union of at most three old
bags. To check running intersection for a vertex, join two of its
old occurrences along the perimeter. This walk stays at occurrences
of the vertex, and any crossing of the incoming decomposition edge
must visit a common position of the child and its parent.

This uses `GNRS.Assembly.Decomposition.visits` for the actual tree
and Mathlib's induced subgraph homomorphism to lift the walk.
-/

noncomputable section
open scoped Classical
namespace GNRS.Polygon
open SimpleGraph Assembly

variable {V : Type*} {n w : ℕ} {H : SimpleGraph V}

/-- The only requirement on an occurrence set is connectedness in
the perimeter cycle. In particular an interval can contain the wrap. -/
def Occurs (B : Fin (n+1) → Set V) (x : V) : Prop :=
  ((rim n).induce {i | x ∈ B i}).Connected

/-- Replace each position in a bag by its full old vertex set. -/
def expand (T : Decomposition (rim n) n) (B : Fin (n+1) → Set V)
    (i : Fin (n+1)) : Set V :=
  {x | ∃ a ∈ T.bag i, x ∈ B a}

variable {T : Decomposition (rim n) n} {B : Fin (n+1) → Set V}

/-- An occurrence in the new bag and an earlier one force an
occurrence in the parent. The two witnessing positions can differ. -/
lemma running {i j : Fin (n+1)} {x : V} (occ : Occurs B x) (lt : j < i)
    (hi : x ∈ expand T B i) (hj : x ∈ expand T B j) :
    x ∈ expand T B (T.parent i) := by
  obtain ⟨a,ha,hxa⟩ := hi
  obtain ⟨b,hb,hxb⟩ := hj
  let A : Set (Fin (n+1)) := {k | x ∈ B k}
  obtain ⟨p⟩ := occ.preconnected ⟨a,hxa⟩ ⟨b,hxb⟩
  have outside : ¬ T.Below j i := fun h => lt.not_ge h.le
  have nz : i ≠ 0 := ((Fin.zero_le _).trans_lt lt).ne'
  let f : (rim n).induce A →g rim n := (Embedding.induce A).toHom
  obtain ⟨z,hz,mem⟩ := T.visits (p.map f) .refl outside ha hb
  rw [Walk.support_map, List.mem_map] at mem
  obtain ⟨y,_,rfl⟩ := mem
  exact ⟨_, ((Decomposition.input_iff nz).mp hz).2, y.property⟩

lemma size (tri : ∀ i, ∃ a b c, T.bag i = {a,b,c})
    (small : ∀ i, (B i).ncard ≤ w) (i) :
    (expand T B i).ncard ≤ 3*w := by
  obtain ⟨a,b,c,h⟩ := tri i
  have eq : expand T B i = B a ∪ (B b ∪ B c) := by
    ext x
    simp [expand,h, or_and_right, exists_or]
  rw [eq]
  exact (Set.ncard_union_le _ _).trans
    ((Nat.add_le_add (small a) ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (small b) (small c)))).trans (by omega))

/-- If every edge has its ends in one indexed bag or in two bags
linked by an allowed chord, the expanded bags form the promised
tree decomposition. -/
theorem expanded {D : Chords n} (ok : Compatible D)
    (small : ∀ i, (B i).ncard ≤ w) (occ : ∀ x, Occurs B x)
    (carry : ∀ x y, H.Adj x y →
      ∃ a b, x ∈ B a ∧ y ∈ B b ∧ (a = b ∨ (a < b ∧ (a,b) ∈ D) ∨ (b < a ∧ (b,a) ∈ D))) :
    ∃ A : Decomposition H n, ∀ i, (A.bag i).ncard ≤ 3*w := by
  obtain ⟨T, tri, chords⟩ := tree ok
  have cover (x : V) : ∃ i, x ∈ expand T B i := by
    obtain ⟨a, ha⟩ := (occ x).nonempty
    obtain ⟨i, hi⟩ := T.cover a
    exact ⟨i, a, hi, ha⟩
  have meet (x y : V) (e : H.Adj x y) : ∃ i, x ∈ expand T B i ∧ y ∈ expand T B i := by
    obtain ⟨a,b,hx,hy,h⟩ := carry x y e
    have pair : ∃ i, a ∈ T.bag i ∧ b ∈ T.bag i := by
      rcases h with rfl | ⟨lt,ab⟩ | ⟨lt,ba⟩
      · obtain ⟨i,hi⟩ := T.cover a
        exact ⟨i,hi,hi⟩
      · exact chords _ _ lt ab
      · obtain ⟨i,hb,ha⟩ := chords _ _ lt ba
        exact ⟨i,ha,hb⟩
    obtain ⟨i,ha,hb⟩ := pair
    exact ⟨i, ⟨a,ha,hx⟩, b,hb,hy⟩
  exact ⟨⟨expand T B,T.parent,T.earlier,fun {_ _ x} => running (occ x),cover,
    fun {_ _} => meet _ _⟩, size tri small⟩

/-- In particular, join a graph respecting an ordered perimeter to
a vortex described by a cyclic system of bags. Here `w` bounds bag
size itself. If the usual width is `k`, put `w = k+1`. -/
theorem glued {F K : SimpleGraph V} (p : Fin (n+1) → V)
    (small : ∀ i, (B i).ncard ≤ w) (occ : ∀ x, Occurs B x)
    (at_pos : ∀ i, p i ∈ B i)
    (chords : ∀ a b c d, a < b → b < c → c < d →
      F.Adj (p a) (p c) → F.Adj (p b) (p d) → False)
    (ends : ∀ x y, F.Adj x y → ∃ i j, p i = x ∧ p j = y)
    (local_edges : ∀ x y, K.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i) :
    ∃ A : Decomposition (F ⊔ K) n, ∀ i, (A.bag i).ncard ≤ 3*w := by
  let D : Chords n := {q | F.Adj (p q.1) (p q.2)}
  apply expanded (D := D) (fun {_ _ _ _} => chords _ _ _ _) small occ
  intro x y e
  change F.Adj x y ∨ K.Adj x y at e
  rcases e with e | e
  · obtain ⟨i,j,rfl,rfl⟩ := ends _ _ e
    refine ⟨i,j,at_pos i,at_pos j,?_⟩
    rcases lt_trichotomy i j with lt | eq | lt
    · exact .inr (.inl ⟨lt,e⟩)
    · exact .inl eq
    · exact .inr (.inr ⟨lt,e.symm⟩)
  · obtain ⟨i,hx,hy⟩ := local_edges _ _ e
    exact ⟨i,i,hx,hy,.inl rfl⟩

#print axioms Occurs
#print axioms running
#print axioms size
#print axioms expanded
#print axioms glued

end GNRS.Polygon
