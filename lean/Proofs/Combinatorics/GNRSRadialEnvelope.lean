import Proofs.Combinatorics.GNRSLocalInput

/-!
# The largest height allowed by the suffix constraints

This is the envelope in §3.4 of `Papers/gnrs-article.tex`. Instead of
minimizing over walks, take the pointwise supremum of the heights satisfying
the one-edge recursion. The upper bound along any witness follows by induction
on the walk, and a local increase gives a predecessor at every nonboundary
vertex. These are the two directions needed to reweight the graph.
-/

noncomputable section
namespace GNRS.Trace.Radial
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} {D : Tight G} {Z : Set V}
  {a : ℝ} {H : V → ℝ} {x y : V}

/-- Regard the original tight lengths as undirected positive edge weights. -/
lemma lengths (D : Tight G) : Lengths G D.len :=
  ⟨D.pos, fun _ _ e => D.symm e⟩

/-- Keep the height fixed both on the connected exterior and at its
neighbors. The maximum at a vertex permits starting a new suffix there. -/
structure Feasible (D : Tight G) (Z : Set V) (a : ℝ) (H : V → ℝ) : Prop where
  major : ∀ v, D.h v ≤ H v
  boundary : ∀ v, v ∈ Z ∨ (∃ z ∈ Z, G.Adj v z) → H v = D.h v
  step : ∀ v w, G.Adj v w → H v ≤ max (D.h v) (H w + a * D.len v w)

/-- The feasible family is nonempty even if the exterior is the whole graph. -/
lemma initial (D : Tight G) (Z : Set V) (a : ℝ) : Feasible D Z a D.h :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => le_max_left _ _⟩

namespace Feasible

variable (F : Feasible D Z a H)
include F

/-- Each permitted increase is at most the edge length. -/
lemma edge (ha : a ≤ 1) (e : G.Adj x y) : H x - H y ≤ D.len x y := by
  have h : D.h x - D.h y ≤ D.len x y := by
    rw [D.tight _ _ e, abs_sub_comm]
    exact le_abs_self _
  have s := mul_le_mul_of_nonneg_right ha (D.pos _ _ e).le
  rw [one_mul] at s
  rcases le_max_iff.mp (F.step x y e) with h' | h' <;>
    linarith only [h, h', s, F.major y]

/-- Both edge directions give the original Lipschitz constant along walks. -/
lemma lip [Fintype V] (ha : a ≤ 1) (x y : V) :
    |H x - H y| ≤ distance G D.len x y := by
  obtain ⟨p, hp⟩ := (lengths D).shortest D.connected x y
  rw [distance_eq hp]
  refine along_walk (d := fun v w => |H v - H w|) (by simp) (fun _ _ _ => abs_sub_le _ _ _)
    (fun v w e => abs_le.mpr ⟨?_, F.edge ha e⟩) p
  have t := F.edge ha e.symm
  rw [D.symm e.symm] at t
  linarith only [t]

/-- Advance one vertex at a time. Keeping the suffix cost in the
induction hypothesis automatically accounts for every return to the
exterior and every repeated visit. -/
lemma walk {B : ℝ} (p : G.Walk x y)
    (start : H x + a * Signed.cost D.len p ≤ B)
    (suffix : ∀ {v : V} (q : G.Walk x v) (r : G.Walk v y),
      p = q.append r → D.h v + a * Signed.cost D.len r ≤ B) : H y ≤ B := by
  induction p with
  | nil => simpa only [Signed.cost_nil, mul_zero, add_zero] using start
  | @cons x v y e p ih =>
    apply ih
    · have base := suffix (.cons e .nil) p rfl
      rw [Signed.cost_cons, mul_add] at start
      have step := F.step v x e.symm
      rw [D.symm e.symm] at step
      rcases le_max_iff.mp step with u | u <;> linarith only [base, start, u]
    · intro w q r he
      exact suffix (.cons e q) r (by rw [he]; rfl)

/-- An access certificate implies a small error at its endpoint. -/
lemma gap {θ : ℝ} (h : Access D Z a θ x y) :
    H x - D.h x ≤ θ * distance G D.len x y := by
  obtain ⟨z, hz, p, hp⟩ := h
  apply sub_le_iff_le_add.mpr
  apply F.walk p
  · rw [F.boundary z (.inl hz)]
    linarith only [hp .nil p rfl]
  · intro v q r he
    linarith only [hp q r he]

end Feasible

variable [Fintype V]

/-- Take the supremum separately at each vertex. The step inequalities
are monotone in their right-hand neighbors, so the result is still feasible. -/
theorem maximal (D : Tight G) (hz : Z.Nonempty) (ha : a ≤ 1) :
    ∃ H, Feasible D Z a H ∧ ∀ F, Feasible D Z a F → ∀ v, F v ≤ H v := by
  obtain ⟨o, ho⟩ := hz
  let S (v : V) := {s : ℝ | ∃ F, Feasible D Z a F ∧ F v = s}
  have mem (v : V) : D.h v ∈ S v := ⟨_, initial D Z a, rfl⟩
  have bd (v : V) : BddAbove (S v) := by
    refine ⟨distance G D.len v o + D.h o, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    have t := (abs_le.mp (hF.lip ha v o)).2
    rw [hF.boundary o (.inl ho)] at t
    exact sub_le_iff_le_add.mp t
  let H (v : V) := sSup (S v)
  have top (F) (hF : Feasible D Z a F) (v : V) : F v ≤ H v :=
    le_csSup (bd v) ⟨_, hF, rfl⟩
  refine ⟨H, ⟨top _ (initial D Z a), ?_, ?_⟩, top⟩
  · intro v hv
    apply le_antisymm _ (top _ (initial D Z a) v)
    apply csSup_le (Set.nonempty_of_mem (mem v))
    rintro _ ⟨F, hF, rfl⟩
    exact (hF.boundary v hv).le
  · intro v w e
    apply csSup_le (Set.nonempty_of_mem (mem v))
    rintro _ ⟨F, hF, rfl⟩
    exact (hF.step _ _ e).trans (max_le_max le_rfl (add_le_add_left (top F hF w) _))

/-- At an interior vertex, a strict allowance at every neighbor would
let us increase this coordinate alone. Neighbor inequalities only become
weaker. The finite minimum uses the original graph, with no choice of
a shortest witness or tie breaking between suffixes. -/
theorem predecessor (F : Feasible D Z a H)
    (top : ∀ f, Feasible D Z a f → ∀ v, f v ≤ H v)
    (hx : x ∉ Z) (hn : ¬ ∃ z ∈ Z, G.Adj x z) :
    ∃ w, G.Adj x w ∧ H w + a * D.len x w ≤ H x := by
  classical
  by_contra! bad
  let S : Finset V := insert x (Finset.univ.filter fun w => G.Adj x w)
  let b (w : V) := if w = x then H x + 1 else H w + a * D.len x w
  obtain ⟨w, hw, hm⟩ := Finset.exists_min_image S b ⟨x, Finset.mem_insert_self _ _⟩
  have hlt : H x < b w := by
    unfold b
    split
    · linarith
    · rename_i ne
      exact bad w (Finset.mem_filter.mp ((Finset.mem_insert.mp hw).resolve_left ne)).2
  let f (v : V) := if v = x then b w else H v
  have raised (v : V) : H v ≤ f v := by
    by_cases h : v = x
    · simpa only [f, h, ite_true] using hlt.le
    · simp [f, h]
  have hf : Feasible D Z a f := by
    refine ⟨fun v => (F.major v).trans (raised v), ?_, ?_⟩
    · intro v hv
      have hne : v ≠ x := by
        rintro rfl
        exact hv.elim hx hn
      simpa only [f, ite_eq_right hne] using F.boundary v hv
    · intro v y e
      by_cases hv : v = x
      · subst v
        have le := hm y (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, e⟩))
        rw [show f x = b w by simp [f]]
        rw [show b y = H y + a * D.len x y by simp [b, e.ne.symm]] at le
        exact le.trans ((add_le_add_left (raised y) _).trans (le_max_right _ _))
      · rw [show f v = H v by simp [f, hv]]
        exact (F.step _ _ e).trans (max_le_max le_rfl (add_le_add_left (raised y) _))
  have t := top f hf x
  rw [show f x = b w by simp [f]] at t
  exact hlt.not_ge t

#print axioms lengths
#print axioms initial
#print axioms Feasible.edge
#print axioms Feasible.lip
#print axioms Feasible.walk
#print axioms Feasible.gap
#print axioms maximal
#print axioms predecessor

end GNRS.Trace.Radial
