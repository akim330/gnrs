import Proofs.Combinatorics.GNRSHereditary

/-!
# Element of the component law used by a small cell

In `lem:loc` of `Papers/gnrs-article.tex`, take a vertex of the cell
and its closed ball of twice the cell diameter bound. The ball avoids
the terminals and induces a connected subgraph. All shortest walks
between cell vertices stay in this ball. Heredity on connected
subgraphs therefore gives a law on the cell in the original metric.
-/

noncomputable section
open scoped Classical
namespace GNRS.Extend
open SimpleGraph Problem Assembly

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {x y z : V} {Z T : Set V} {R β : ℝ} {h : V → ℝ}

/-- A law can be stored on the ambient type; its behavior outside
the cell is irrelevant. -/
def Inside (d : V → V → ℝ) (h : V → ℝ) (β : ℝ) (T : Set V) : Prop :=
  ∃ L : Law V, ∀ x ∈ T, ∀ y ∈ T, L.oneMass x - L.oneMass y = h x - h y ∧
    β * d x y ≤ L.cost x y ∧ L.cost x y ≤ d x y

/-- Lifting a walk to an induced subgraph preserves its weighted cost. -/
lemma cost_induce (l : V → V → ℝ) (U : Set V) (p : G.Walk x y)
    (hp : ∀ z ∈ p.support, z ∈ U) :
    Signed.cost (fun a b : U => l a b) (p.induce U hp) = Signed.cost l p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [Walk.induce_cons, Signed.cost_cons, Signed.cost_cons, ih]

variable [Fintype V] (gc : G.Connected) (hl : Lengths G l)

include gc hl

/-- Distance from the start does not exceed the total length at any
visit on a shortest walk. -/
lemma prefix_le {p : G.Walk x y} (hp : Signed.Minimizes l p) (hz : z ∈ p.support) :
    distance G l x z ≤ distance G l x y := by
  obtain ⟨q, r, he⟩ := Walk.mem_support_iff_exists_append.mp hz
  rw [distance_eq hp, he, Signed.cost_append]
  exact (hl.dist_le gc q).trans (le_add_of_nonneg_right (hl.cost_nonneg r))

lemma ball_connected (o : V) (hr : 0 ≤ R) :
    (G.induce {v | distance G l o v ≤ R}).Connected := by
  have ho := (hl.dist_zero gc o).le.trans hr
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨o, ho⟩, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨p, hp⟩ := hl.shortest gc o y
  exact ⟨p.induce _ (fun _ hz => (prefix_le gc hl hp hz).trans hy)⟩

/-- Any connected subgraph with the height property supplies a cell
law when it contains a shortest walk for every pair from the cell. -/
theorem inside_of_subgraph (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (U : Set V) (hu : Prescribed (G.induce U) β) (htu : T ⊆ U)
    (short : ∀ x ∈ T, ∀ y ∈ T, ∃ p : G.Walk x y,
      Signed.Minimizes l p ∧ ∀ z ∈ p.support, z ∈ U) :
    Inside (distance G l) h β T := by
  let m (x y : U) := l x y
  have hm : Lengths (G.induce U) m :=
    ⟨fun _ _ e => hl.pos _ _ e, fun _ _ e => hl.symm _ _ e⟩
  have lo : ∀ x y : U, distance G l x y ≤ distance (G.induce U) m x y :=
    hm.of_edges hu.1 (fun _ => hl.dist_zero gc _) (fun _ _ _ => hl.triangle gc _ _ _)
      (fun _ _ e => hl.dist_le_edge gc e)
  obtain ⟨L, hL, hD⟩ := hu.2 m hm (fun x : U => h x)
    (fun x y => (hh _ _).trans (lo x y))
  let := hu.1.nonempty
  let f : V → U := Function.invFun Subtype.val
  have hf : Function.LeftInverse f Subtype.val := Function.leftInverse_invFun Subtype.val_injective
  refine ⟨L.pullback f, ?_⟩
  intro x hx y hy
  let a : U := ⟨x, htu hx⟩
  let b : U := ⟨y, htu hy⟩
  obtain ⟨p, hp, hi⟩ := short x hx y hy
  have he : distance (G.induce U) m a b = distance G l x y := by
    apply le_antisymm _ (lo a b)
    exact (hm.dist_le hu.1 (p.induce U hi)).trans_eq
      ((cost_induce l U p hi).trans (distance_eq hp).symm)
  have hx' : f x = a := hf a
  have hy' : f y = b := hf b
  rw [Law.pullback_oneMass, Law.pullback_oneMass, Law.pullback_cost, hx', hy', ← he]
  exact ⟨hL a b, hD a b⟩

/-- The intrinsic component law is available on every small cell far
from the terminals, including cells with no vertices. -/
theorem inside_of_components (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (comp : Componentwise (G.induce Zᶜ) β) (hr : 0 < R)
    (diam : ∀ x ∈ T, ∀ y ∈ T, distance G l x y ≤ R)
    (away : ∀ x ∈ T, ∀ z ∈ Z, 2 * R < distance G l x z) :
    Inside (distance G l) h β T := by
  rcases T.eq_empty_or_nonempty with he | ⟨o, ho⟩
  · subst T
    exact ⟨Law.blank 0 le_rfl, fun _ hx => False.elim hx⟩
  let U := {v | distance G l o v ≤ 2 * R}
  have hu : U ⊆ Zᶜ := fun v hv hz => (away o ho v hz).not_ge hv
  have hc : (G.induce U).Connected := ball_connected gc hl o (by linarith only [hr])
  have hp := comp.connected_subgraph hc (fun v => ⟨v, hu v.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun v : ↥(Zᶜ) => (v : V)) e)) (fun _ _ e => e)
  have htu : T ⊆ U := fun x hx => (diam o ho x hx).trans (by linarith only [hr])
  apply inside_of_subgraph gc hl hh U hp htu
  intro x hx y hy
  obtain ⟨p, hmin⟩ := hl.shortest gc x y
  refine ⟨p, hmin, ?_⟩
  intro z hz
  change distance G l o z ≤ 2 * R
  linarith only [hl.triangle gc o x z, diam o ho x hx, diam x hx y hy, prefix_le gc hl hmin hz]

#print axioms Inside
#print axioms cost_induce
#print axioms prefix_le
#print axioms ball_connected
#print axioms inside_of_subgraph
#print axioms inside_of_components

end GNRS.Extend
