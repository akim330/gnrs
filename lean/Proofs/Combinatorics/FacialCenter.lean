import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# A facial triangle has no two separated approximate centers

The graph input is the exclusion of a rooted two-by-three minor. In a
plane drawing with three cofacial terminals, adding a common neighbor
in the face would turn such a minor into a K₃,₃ minor. We do not need a
formal theory of drawings to state and prove the metric implication.
-/

namespace GNRS.Facial
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {d : V → V → ℝ}

/-- A shortest path toward any distinct vertex starts with an adjacent
strict descent in distance to the destination. This is the local form
of the shortest-path property for arbitrary positive real lengths. -/
structure Geodesic (G : SimpleGraph V) (d : V → V → ℝ) : Prop where
  /-- Zero length at a vertex. -/
  diag : ∀ x, d x x = 0
  /-- Only undirected graphs are considered. -/
  sym : ∀ x y, d x y = d y x
  /-- Shortest distances can be bounded by routing through another vertex. -/
  tri : ∀ x y z, d x z ≤ d x y + d y z
  /-- The descending edge realizes the first part of a shortest path. -/
  step : ∀ x y, x ≠ y → ∃ z, G.Adj x z ∧ d z y < d x y ∧ d x y = d x z + d z y

/-- Adjacency of branch sets is witnessed by a single crossing edge. -/
def Touch (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, G.Adj u v

/-- A rooted K₂,₃ minor with three specified terminals on the larger side.
There is no prohibition on additional adjacencies among branch sets. -/
def Fork (G : SimpleGraph V) (t : Fin 3 → V) : Prop :=
  ∃ (A B : Set V) (C : Fin 3 → Set V),
    (G.induce A).Connected ∧ (G.induce B).Connected ∧ Disjoint A B ∧
    (∀ i, t i ∈ C i ∧ (G.induce (C i)).Connected ∧
      Disjoint A (C i) ∧ Disjoint B (C i) ∧ Touch G A (C i) ∧ Touch G B (C i)) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j))

/-- The closed source ball will form a connected branch set. -/
def ball (d : V → V → ℝ) (x : V) (e : ℝ) : Set V := {z | d x z ≤ e}

/-- A tail consists of all vertices beyond the source ball on any
geodesic from x to i. This avoids picking or coordinating shortest paths. -/
def tail (d : V → V → ℝ) (x i : V) (e : ℝ) : Set V :=
  {z | e < d x z ∧ d x i = d x z + d z i}

variable [Finite V]

/-- A nonempty finite set is connected if every point except its root
has a neighbor inside the set with strictly smaller potential. -/
private lemma descent {S : Set V} (f : V → ℝ) (r : V) (hr : r ∈ S)
    (down : ∀ v ∈ S, v ≠ r → ∃ u ∈ S, G.Adj v u ∧ f u < f v) :
    (G.induce S).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨r,hr⟩, ?_⟩
  intro v
  by_contra bad
  let T : Set S := {w | ¬ (G.induce S).Reachable ⟨r,hr⟩ w}
  obtain ⟨w, hw, least⟩ := Set.exists_min_image T (fun w => f w.val)
    (Set.toFinite _) ⟨v, bad⟩
  have ne : w.val ≠ r := by
    intro eq
    have same : w = ⟨r,hr⟩ := Subtype.ext eq
    exact hw (same ▸ (show (G.induce S).Reachable w w from .rfl))
  obtain ⟨u, hu, edge, lt⟩ := down w w.property ne
  have lifted : (G.induce S).Adj w ⟨u,hu⟩ := edge
  exact lt.not_ge (least ⟨u,hu⟩ (fun path => hw (path.trans lifted.symm.reachable)))

/-- The step property supplies descent from every point of a ball. -/
private lemma ball_connected (geo : Geodesic G d) (x : V) {e : ℝ} (he : 0 ≤ e) :
    (G.induce (ball d x e)).Connected := by
  apply descent (fun z => d z x) x (show d x x ≤ e by rwa [geo.diag])
  intro v hv ne
  obtain ⟨u, edge, lt, _⟩ := geo.step v x ne
  refine ⟨u, ?_, edge, lt⟩
  change d x u ≤ e
  change d x v ≤ e at hv
  rw [geo.sym x u]
  rw [geo.sym x v] at hv
  exact lt.le.trans hv

omit [Finite V] in
/-- A shortest step toward the terminal stays in the tail. Equality
in the triangle inequality is inherited by the remaining segment. -/
private lemma next_on_path (geo : Geodesic G d) {x i v : V}
    (onPath : d x i = d x v + d v i) (ne : v ≠ i) :
    ∃ u, G.Adj v u ∧ d u i < d v i ∧ d x v < d x u ∧ d x i = d x u + d u i := by
  obtain ⟨u, edge, lt, eq⟩ := geo.step v i ne
  have same : d x i = d x u + d u i := by
    linarith only [geo.tri x u i, geo.tri x v u, onPath, eq]
  exact ⟨u, edge, lt, by linarith only [lt, onPath, same], same⟩

/-- The two tails share their terminal. Every other vertex descends
toward it inside the same tail, so their union is connected. -/
private lemma tails_connected (geo : Geodesic G d) {x y i : V} {e : ℝ}
    (far : e < d x i) :
    (G.induce (tail d x i e ∪ tail d y i e)).Connected := by
  have advance (z v : V) (h : v ∈ tail d z i e) (ne : v ≠ i) :
      ∃ u ∈ tail d z i e, G.Adj v u ∧ d u i < d v i := by
    obtain ⟨u, adj, lt, away, eq⟩ := next_on_path geo h.2 ne
    exact ⟨u, ⟨h.1.trans away, eq⟩, adj, lt⟩
  apply descent (fun v => d v i) i (Or.inl ⟨far, by rw [geo.diag, add_zero]⟩)
  intro v hv ne
  rcases hv with h | h
  · obtain ⟨u, hu, edge, lt⟩ := advance x v h ne
    exact ⟨u, Or.inl hu, edge, lt⟩
  · obtain ⟨u, hu, edge, lt⟩ := advance y v h ne
    exact ⟨u, Or.inr hu, edge, lt⟩

/-- A last vertex of the closed ball on a shortest path has a neighbor
in the tail. Existence follows by minimizing distance to the terminal. -/
private lemma touches_tail (geo : Geodesic G d) {x i : V} {e : ℝ}
    (he : 0 ≤ e) (far : e < d x i) : Touch G (ball d x e) (tail d x i e) := by
  let S := {v | d x v ≤ e ∧ d x i = d x v + d v i}
  have start : x ∈ S := ⟨by rwa [geo.diag], by rw [geo.diag, zero_add]⟩
  obtain ⟨v, hv, least⟩ := Set.exists_min_image S (fun v => d v i) (Set.toFinite _) ⟨x,start⟩
  have ne : v ≠ i := by
    intro eq
    subst v
    exact far.not_ge hv.1
  obtain ⟨u, adj, lt, _, eq⟩ := next_on_path geo hv.2 ne
  have out : e < d x u := lt_of_not_ge fun hu => lt.not_ge (least u ⟨hu,eq⟩)
  exact ⟨v, hv.1, u, ⟨out,eq⟩, adj⟩

/-- If both points are within e of the three tripod radii from above,
either they are within 4e of one another or the graph contains the
rooted minor. The disjoint branch sets are constructed explicitly. -/
theorem center_diameter (geo : Geodesic G d) (t : Fin 3 → V) (r : Fin 3 → ℝ)
    (arms : ∀ i j, i ≠ j → d (t i) (t j) = r i + r j) (exclude : ¬ Fork G t)
    (x y : V) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ i, d x (t i) ≤ r i + e) (hy : ∀ i, d y (t i) ≤ r i + e) :
    d x y ≤ 4 * e := by
  by_contra! far
  -- Every approximate center is also bounded from below at each tip
  -- by comparing with any one of the other two tips.
  have below (u : V) (hu : ∀ i, d u (t i) ≤ r i + e) (i : Fin 3) :
      r i - e ≤ d u (t i) := by
    obtain ⟨j, hji⟩ := exists_ne i
    linarith only [geo.tri (t i) u (t j), geo.sym (t i) u, arms i j hji.symm, hu j]
  -- A geodesic from one source to a tip misses the other source ball.
  have misses (u v : V) (hu : ∀ i, d u (t i) ≤ r i + e)
      (hv : ∀ i, d v (t i) ≤ r i + e) (apart : 4 * e < d u v)
      (i : Fin 3) (z : V) (eq : d u (t i) = d u z + d z (t i)) : e < d v z := by
    linarith only [geo.tri u z v, geo.sym z v, geo.tri v z (t i),
      hu i, below v hv i, apart, eq]
  have rev : 4 * e < d y x := by rwa [geo.sym]
  have outsideX (i : Fin 3) := misses y x hy hx rev i (t i) (by rw [geo.diag, add_zero])
  have outsideY (i : Fin 3) := misses x y hx hy far i (t i) (by rw [geo.diag, add_zero])
  let C (i : Fin 3) := tail d x (t i) e ∪ tail d y (t i) e
  apply exclude
  refine ⟨ball d x e, ball d y e, C, ball_connected geo x he, ball_connected geo y he,
    Set.disjoint_left.mpr ?_, ?_, ?_⟩
  · intro z hz hz'
    change d x z ≤ e at hz
    change d y z ≤ e at hz'
    linarith only [geo.tri x z y, geo.sym z y, hz, hz', he, far]
  · intro i
    obtain ⟨u, hu, v, hv, edge⟩ := touches_tail geo he (outsideX i)
    obtain ⟨u', hu', v', hv', edge'⟩ := touches_tail geo he (outsideY i)
    refine ⟨Or.inl ⟨outsideX i, by rw [geo.diag, add_zero]⟩,
      tails_connected geo (outsideX i), Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_,
      ⟨u, hu, v, Or.inl hv, edge⟩, ⟨u', hu', v', Or.inr hv', edge'⟩⟩
    · rintro z hz (h | h)
      · exact h.1.not_ge hz
      · exact (misses y x hy hx rev i z h.2).not_ge hz
    · rintro z hz (h | h)
      · exact (misses x y hx hy far i z h.2).not_ge hz
      · exact h.1.not_ge hz
  · -- Every point of a tail belongs to the open ball at its tip.
    -- These three open balls are disjoint, even for unequal radii.
    have near (i : Fin 3) (z : V) (h : z ∈ C i) : d z (t i) < r i := by
      rcases h with h | h
      · linarith only [hx i, h.1, h.2]
      · linarith only [hy i, h.1, h.2]
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi hj
    linarith only [geo.tri (t i) z (t j), geo.sym (t i) z, arms i j ne,
      near i z hi, near j z hj]

/-- The useful witness form. For every pair there is a tip such that
the sum of the two excesses beyond its radius pays for a quarter of
the pair distance. A zero pair is covered without assuming strictness. -/
theorem excess (geo : Geodesic G d) (t : Fin 3 → V) (r : Fin 3 → ℝ)
    (arms : ∀ i j, i ≠ j → d (t i) (t j) = r i + r j) (exclude : ¬ Fork G t)
    (x y : V) :
    ∃ i, d x y / 4 ≤ max (d x (t i) - r i) 0 + max (d y (t i) - r i) 0 := by
  -- Take the greatest of the three sums, which bounds each excess.
  let f (i : Fin 3) := max (d x (t i) - r i) 0 + max (d y (t i) - r i) 0
  obtain ⟨i, _, biggest⟩ := Set.exists_max_image Set.univ f (Set.toFinite _) ⟨0,trivial⟩
  have hx (j : Fin 3) : d x (t j) ≤ r j + f i := by
    apply (show d x (t j) ≤ r j + f j from ?_).trans (add_le_add_right (biggest j trivial) _)
    unfold f
    linarith only [le_max_left (d x (t j) - r j) 0, le_max_right (d y (t j) - r j) 0]
  have hy (j : Fin 3) : d y (t j) ≤ r j + f i := by
    apply (show d y (t j) ≤ r j + f j from ?_).trans (add_le_add_right (biggest j trivial) _)
    unfold f
    linarith only [le_max_left (d y (t j) - r j) 0, le_max_right (d x (t j) - r j) 0]
  have he : 0 ≤ f i := add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨i, ?_⟩
  change d x y / 4 ≤ f i
  linarith only [center_diameter geo t r arms exclude x y (f i) he hx hy]

/-!
## A bounded list of approximate centers

Each point has its own error radius. A greedy list can therefore serve
all distance scales at once. If the list is large we obtain the branch
sets of a rooted complete bipartite minor, with the three terminals on
one side. This is the packing argument used in Research/GNRSGenus.md.
-/

/-- Centers indexed by actual vertices avoid an arbitrary enumeration.
Each selected vertex supplies one disjoint branch set touching the three
terminal branch sets. No condition is imposed on extra adjacencies. -/
def ManyCenters (G : SimpleGraph V) (t : Fin 3 → V) (m : ℕ) : Prop :=
  ∃ (S : Finset V) (B : V → Set V) (C : Fin 3 → Set V),
    m ≤ S.card ∧
    (∀ x ∈ S, (G.induce (B x)).Connected) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (B x) (B y)) ∧
    (∀ i, t i ∈ C i ∧ (G.induce (C i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    ∀ x ∈ S, ∀ i, Disjoint (B x) (C i) ∧ Touch G (B x) (C i)

/-- Separation measured at both endpoints produces a rooted minor.
Paths from one center miss every other center ball, even for unequal
errors. The strict tail inequality separates the three terminal sets. -/
theorem many_of_separated (geo : Geodesic G d) (t : Fin 3 → V) (r : Fin 3 → ℝ)
    (arms : ∀ i j, i ≠ j → d (t i) (t j) = r i + r j)
    (e : V → ℝ) (he : ∀ x, 0 ≤ e x) (tip : ∀ x i, d x (t i) ≤ r i + e x)
    (S : Finset V) (size : 2 ≤ S.card)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 * e x < d x y) :
    ManyCenters G t S.card := by
  have below (v : V) (i : Fin 3) : r i - e v ≤ d v (t i) := by
    obtain ⟨j, ne⟩ := exists_ne i
    linarith only [geo.tri (t i) v (t j), geo.sym (t i) v, arms i j ne.symm, tip v j]
  have misses (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (ne : x ≠ y)
      (i : Fin 3) (z : V) (path : d x (t i) = d x z + d z (t i)) :
      e y < d y z := by
    linarith only [geo.tri x z y, geo.sym z y, geo.tri y z (t i), tip x i, below y i,
      path, sep x hx y hy ne, sep y hy x hx ne.symm, geo.sym x y]
  obtain ⟨a,ha,b,hb,diff⟩ := Finset.one_lt_card.mp (show 1 < S.card from size)
  have outside (x : V) (hx : x ∈ S) (i : Fin 3) : e x < d x (t i) := by
    by_cases eq : a = x
    · subst x
      exact misses b hb a ha diff.symm i (t i) (by rw [geo.diag, add_zero])
    exact misses a ha x hx eq i (t i) (by rw [geo.diag, add_zero])
  let C (i : Fin 3) := {z | ∃ x ∈ S, z ∈ tail d x (t i) (e x)}
  have atTip (i : Fin 3) : t i ∈ C i :=
    ⟨a,ha,outside a ha i, by rw [geo.diag, add_zero]⟩
  have near (i : Fin 3) (z : V) (hz : z ∈ C i) : d z (t i) < r i := by
    obtain ⟨x, _, h⟩ := hz
    linarith only [tip x i, h.1, h.2]
  refine ⟨S, fun x => ball d x (e x), C, le_rfl,
    fun x _ => ball_connected geo x (he x), ?_, ?_, ?_, ?_⟩
  · intro x hx y hy ne
    apply Set.disjoint_left.mpr
    intro z hz hw
    change d x z ≤ e x at hz
    change d y z ≤ e y at hw
    linarith only [hz, hw, geo.tri x z y, geo.sym z y, geo.sym x y,
      sep x hx y hy ne, sep y hy x hx ne.symm, he x, he y]
  · intro i
    refine ⟨atTip i, descent (fun z => d z (t i)) (t i) (atTip i) ?_⟩
    intro z hz ne
    obtain ⟨x,hx,h⟩ := hz
    obtain ⟨u,adj,lt,far,eq⟩ := next_on_path geo h.2 ne
    exact ⟨u, ⟨x,hx,h.1.trans far,eq⟩,adj,lt⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi hj
    linarith only [geo.tri (t i) z (t j), geo.sym (t i) z, arms i j ne,
      near i z hi, near j z hj]
  · intro x hx i
    obtain ⟨u,hu,v,hv,adj⟩ := touches_tail geo (he x) (outside x hx i)
    refine ⟨Set.disjoint_left.mpr ?_, ⟨u,hu,v,⟨x,hx,hv⟩,adj⟩⟩
    intro z hz hc
    obtain ⟨y,hy,h⟩ := hc
    by_cases eq : y = x
    · subst y
      exact h.1.not_ge hz
    exact (misses y hy x hx eq i z h.2).not_ge hz

omit [Finite V] in
/-- Greedily select the least remaining error. A discarded point is
within four times its own error of the chosen point. A retained one
is far enough for both inequalities because its error is no smaller. -/
private theorem greedy (geo : Geodesic G d) (e : V → ℝ) (he : ∀ x, 0 ≤ e x)
    (A : Finset V) :
    ∃ S : Finset V, S ⊆ A ∧ (∀ z ∈ A, ∃ x ∈ S, d z x ≤ 4 * e z) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 * e x < d x y := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with empty | full
    · subst A
      exact ⟨∅, by simp⟩
    obtain ⟨a,ha,least⟩ := A.exists_min_image e full
    let T := A.filter fun z => 4 * e z < d z a
    have sub : T ⊆ A := Finset.filter_subset _ _
    have small : T ⊂ A := by
      refine ⟨sub, fun h => ?_⟩
      have bad := (Finset.mem_filter.mp (h ha)).2
      linarith only [bad,geo.diag a,he a]
    obtain ⟨S,hS,cover,apart⟩ := ih T small
    have far (x : V) (hx : x ∈ S) : 4 * e x < d x a :=
      (Finset.mem_filter.mp (hS hx)).2
    refine ⟨insert a S, Finset.insert_subset ha (hS.trans sub), ?_, ?_⟩
    · intro z hz
      by_cases h : 4 * e z < d z a
      · obtain ⟨x,hx,dist⟩ := cover z (Finset.mem_filter.mpr ⟨hz,h⟩)
        exact ⟨x, Finset.mem_insert_of_mem hx, dist⟩
      exact ⟨a, Finset.mem_insert_self _ _, le_of_not_gt h⟩
    · intro x hx y hy ne
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact False.elim (ne rfl)
        linarith only [far y hyS, least y (sub (hS hyS)), geo.sym x y]
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact far x hxS
      exact apart x hxS y hyS ne

/-- One list of fewer than m representatives covers all approximate
centers at their individual radii, including all exact centers. -/
theorem center_cover (geo : Geodesic G d) (t : Fin 3 → V) (r : Fin 3 → ℝ)
    (arms : ∀ i j, i ≠ j → d (t i) (t j) = r i + r j)
    (e : V → ℝ) (he : ∀ x, 0 ≤ e x) (tip : ∀ x i, d x (t i) ≤ r i + e x)
    (m : ℕ) (hm : 2 ≤ m) (exclude : ¬ ManyCenters G t m) :
    ∃ S : Finset V, S.card < m ∧ ∀ z, ∃ x ∈ S, d z x ≤ 4 * e z := by
  let _ := Fintype.ofFinite V
  obtain ⟨S, _, cover, sep⟩ := greedy geo e he Finset.univ
  refine ⟨S, ?_, fun z => cover z (Finset.mem_univ z)⟩
  by_contra! big
  obtain ⟨U,B,C,size,model⟩ := many_of_separated geo t r arms e he tip S (hm.trans big) sep
  exact exclude ⟨U,B,C,big.trans size,model⟩

end GNRS.Facial

#print axioms GNRS.Facial.center_diameter
#print axioms GNRS.Facial.excess
#print axioms GNRS.Facial.many_of_separated
#print axioms GNRS.Facial.center_cover
