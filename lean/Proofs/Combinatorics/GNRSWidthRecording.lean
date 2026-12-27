import Proofs.Combinatorics.GNRSWidthAttachment

/-!
# The tree of recording bags

The recording graph below only encodes which comparisons are
available. Its edges connect points with meeting or adjacent cells.
The metric used throughout is the pendant metric `D`, independent of
this auxiliary graph. A recorded point crossing a tree edge has
a true incidence on the adhesion itself.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

  {i j t : Fin (n+1)} {p q : P.X} {x y : V}

/-- Straddling support forces an incidence in the ordinary separator. -/
theorem straddling (hp : p ∈ P.record (T.bag i)) (hq : p ∈ P.record (T.bag j))
    (below : T.Below i t) (out : ¬ T.Below j t) : p ∈ P.record (T.input t) := by
  obtain ⟨x, xi, hx⟩ := hp
  obtain ⟨y, yj, hy⟩ := hq
  obtain ⟨w⟩ := (P.cell_connected p).preconnected ⟨x, hx⟩ ⟨y, hy⟩
  let f : G.induce (P.cell p) →g G := (Embedding.induce _).toHom
  obtain ⟨z, hz, mem⟩ := T.visits (w.map f) below out xi yj
  rw [Walk.support_map, List.mem_map] at mem
  obtain ⟨z, _, rfl⟩ := mem
  exact ⟨_, hz, z.property⟩

/-- A station containing two given incidences exists whenever they
meet or are adjacent. -/
theorem together (hx : x ∈ P.cell p) (hy : y ∈ P.cell q) (edge : x = y ∨ G.Adj x y) :
    ∃ i, p ∈ P.record (T.bag i) ∧ q ∈ P.record (T.bag i) := by
  rcases edge with rfl | e
  · obtain ⟨i, hi⟩ := T.cover x
    exact ⟨i, ⟨x, hi, hx⟩, ⟨x, hi, hy⟩⟩
  · obtain ⟨i, hi, hj⟩ := T.edge e
    exact ⟨i, ⟨x, hi, hx⟩, ⟨y, hj, hy⟩⟩

/-- Auxiliary graph to express the scope of mandatory implications. -/
def shadow : SimpleGraph P.X where
  Adj p q := p ≠ q ∧ ∃ x ∈ P.cell p, ∃ y ∈ P.cell q, x = y ∨ G.Adj x y
  symm := ⟨by
    rintro p q ⟨ne, x, hx, y, hy, e⟩
    exact ⟨ne.symm, y, hy, x, hx, e.imp Eq.symm Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The same numbered tree, now with the recording bags. -/
def tree : Decomposition P.shadow n where
  bag i := P.record (T.bag i)
  parent := T.parent
  earlier := T.earlier
  running := by
    intro i j p lt hp hq
    have nz := (Fin.zero_le _).trans_lt lt |>.ne'
    obtain ⟨x, hx, mem⟩ := P.straddling hp hq .refl (fun h => lt.not_ge h.le)
    exact ⟨x, ((Decomposition.input_iff nz).mp hx).2, mem⟩
  cover := by
    intro p
    obtain ⟨i, hi⟩ := T.cover (P.foot p)
    exact ⟨i, _, hi, P.foot_mem p⟩
  edge := by
    rintro p q ⟨_, x, hx, y, hy, e⟩
    exact P.together hx hy e

/-- Recording commutes with taking the incoming adhesion, including
the empty interface of the root. -/
theorem input (i : Fin (n+1)) : P.tree.input i = P.record (T.input i) := by
  by_cases nz : i = 0
  · simp [Decomposition.input, nz, record]
  ext p
  rw [Decomposition.input_iff nz]
  constructor
  · rintro ⟨hp, hq⟩
    exact P.straddling (i := i) (j := T.parent i) hp hq .refl
      (fun h => (T.earlier _ nz).not_ge h.le)
  · rintro ⟨x, hx, mem⟩
    obtain ⟨hi, hp⟩ := (Decomposition.input_iff nz).mp hx
    exact ⟨⟨x, hi, mem⟩, ⟨x, hp, mem⟩⟩

/-- The distance from a true vertex to the ordinary separator
is no larger than its distance to any recorded point there. -/
theorem to_true [Fintype V] {B : Set V} (hp : p ∈ P.record B) (x : V) :
    ∃ y ∈ B, distance G l x y ≤ P.D (.inl x) p := by
  by_cases e : Sum.inl x = p
  · subst p
    exact ⟨x, P.true_mem.mp hp, (P.D_true x x).symm.le⟩
  obtain ⟨y, hy, mem⟩ := hp
  exact ⟨y, hy, P.project (p := .inl x) (Set.mem_singleton x) mem e⟩

#print axioms straddling
#print axioms together
#print axioms shadow
#print axioms tree
#print axioms input
#print axioms to_true

end GNRS.Width.Display
