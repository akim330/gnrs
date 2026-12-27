import Proofs.Combinatorics.GNRSGridTarget
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Sort

/-!
# Selecting the rows for a grid

We use the good tuples of Diestel, Gorbunov, Jensen and Thomassen,
*Highly connected sets and the excluded grid theorem*, Lemmas 7–8.
A shortest-path layering works directly in a connected graph. Either
there is a long geodesic, or some layer is large. In the latter case
two points of the layer can communicate through the root without
visiting a third point of that layer. Only the order of the tuple
has to agree across columns, not the walks that witness its goodness.
-/

noncomputable section
open scoped Classical
namespace GNRS.Grid.Route
open SimpleGraph

variable {n r d : ℕ}

/-- The consecutive pairs can be joined while avoiding every other
member of the tuple. Different pairs may use the same interior vertex. -/
structure Good (H : SimpleGraph (Fin r)) (f : Fin n → Fin r) : Prop where
  inj : Function.Injective f
  join : ∀ i j : Fin n, i.val + 1 = j.val →
    ∃ p : H.Walk (f i) (f j), ∀ k, f k ∈ p.support → k = i ∨ k = j

/-- Keep a prescribed number of elements of a finite ordered set,
in their original order. -/
theorem select (s : Finset (Fin r)) (h : n ≤ s.card) :
    ∃ f : Fin n ↪o Fin r, ∀ i, f i ∈ s := by
  obtain ⟨t,ht,e⟩ := Finset.exists_subset_card_eq h
  exact ⟨t.orderEmbOfFin e, fun i => ht (t.orderEmbOfFin_mem e i)⟩

variable {H : SimpleGraph (Fin r)} {x y : Fin r}

/-- Each prefix of a shortest walk realizes exactly its own length.
Mathlib's subwalk lemma applies even to the empty prefix. -/
private theorem level {p : H.Walk x y} (hp : p.length = H.dist x y)
    {a : ℕ} (ha : a ≤ p.length) : H.dist x (p.getVert a) = a := by
  rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_take a), Walk.take_length, inf_eq_left.mpr ha]

/-- Only the last vertex of a geodesic can be in its final layer. -/
private theorem last_level {p : H.Walk x y} (hp : p.length = H.dist x y)
    {z : Fin r} (hz : z ∈ p.support) (he : H.dist x z = H.dist x y) : z = y := by
  obtain ⟨a,rfl,ha⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  rw [level hp ha, ← hp] at he
  rw [he, p.getVert_length]

/-- A path of length at least the requested tuple size contains a
good tuple in its natural order. -/
private theorem long_walk {p : H.Walk x y} (hp : p.length = H.dist x y)
    (h : n ≤ p.length) : ∃ f : Fin n → Fin r, Good H f := by
  let f (i : Fin n) := p.getVert i.val
  have inj : Function.Injective f := by
    intro i j e
    have t := congrArg (H.dist x) e
    change H.dist x (p.getVert i.val) = H.dist x (p.getVert j.val) at t
    rw [level hp (i.isLt.le.trans h), level hp (j.isLt.le.trans h)] at t
    exact Fin.ext t
  refine ⟨f,inj,?_⟩
  intro i j ij
  have e : H.Adj (f i) (f j) := by
    unfold f
    rw [← ij]
    exact p.adj_getVert_succ (i.isLt.trans_le h)
  refine ⟨.cons e .nil, ?_⟩
  intro k hk
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  exact hk.imp (fun a => inj a) (fun a => inj a)

/-- In a connected graph on at least `n²` vertices a wide layer or
a long geodesic supplies the desired tuple. -/
theorem good_tuple (hn : 0 < n) (hr : n * n ≤ r) (hc : H.Connected) :
    ∃ f : Fin n → Fin r, Good H f := by
  let x := Classical.choice hc.nonempty
  by_cases large : ∃ y, n ≤ H.dist x y
  · obtain ⟨y,hy⟩ := large
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
    exact long_walk hp (hy.trans_eq hp.symm)
  let : NeZero n := ⟨hn.ne'⟩
  let layer (z : Fin r) : Fin n := ⟨H.dist x z, lt_of_not_ge fun a => large ⟨z,a⟩⟩
  obtain ⟨a,ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card layer
    (n := n) (by simpa only [Fintype.card_fin] using hr)
  obtain ⟨f,hf⟩ := select _ ha
  have depth (i : Fin n) : H.dist x (f i) = a.val :=
    congrArg Fin.val (Finset.mem_filter.mp (hf i)).2
  refine ⟨f,f.injective,?_⟩
  intro i j _
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x (f i)
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist x (f j)
  refine ⟨p.reverse.append q, ?_⟩
  intro k hk
  rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hk
  exact hk.imp (fun h => f.injective (last_level hp h ((depth k).trans (depth i).symm)))
    (fun h => f.injective (last_level hq h ((depth k).trans (depth j).symm)))

/-- Assign one column to each ordered pair (grid column, outgoing
vertical edge). The last row gets a spare column. Pigeonhole on the
tuple itself avoids having to count possible connected graphs. -/
theorem repeated_tuple (hn : 0 < n) (hr : n * n ≤ r)
    (hd : r ^ n * (n * n) ≤ d) (A : Fin d → SimpleGraph (Fin r))
    (hc : ∀ a, (A a).Connected) :
    ∃ (f : Fin n → Fin r) (g : Fin (n * n) ↪o Fin d), ∀ i, Good (A (g i)) f := by
  choose F hF using fun a => good_tuple hn hr (hc a)
  let : NeZero r := ⟨(lt_of_lt_of_le (Nat.mul_pos hn hn) hr).ne'⟩
  obtain ⟨f,hf⟩ := Fintype.exists_le_card_fiber_of_mul_le_card F
    (n := n * n) (by simpa only [Fintype.card_fun,Fintype.card_fin] using hd)
  obtain ⟨g,hg⟩ := select _ hf
  refine ⟨f,g,fun i => ?_⟩
  rw [← (Finset.mem_filter.mp (hg i)).2]
  exact hF _

#print axioms Good
#print axioms select
#print axioms level
#print axioms last_level
#print axioms long_walk
#print axioms good_tuple
#print axioms repeated_tuple

end GNRS.Grid.Route
