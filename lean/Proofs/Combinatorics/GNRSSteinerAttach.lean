import Proofs.Combinatorics.GNRSSteinerData

/-!
# Synchronous attachment in a scattering partition

During one stage the unassigned set shrinks from `U` to `W`. We assign
whole clusters, always through an edge to a previously labeled vertex.
This is a breadth-first search in the cluster graph restricted to a
radius cutoff. The truncated arrival time `u` is constant on clusters
and increases by at most one along each eligible transition. These two
facts will force coverage using only the number of distinct clusters
visited by replacement walks.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {K U W : Set V} {r u : V → ℝ} {b d : ℝ} {t m : ℕ}
  {P : Parameters b t} {f g : V → K} {c : V → V}

/-- A cluster is allowed if every one of its vertices lies within the
cutoff. Unlike restricting the vertex set before scattering, this allows
replacement walks to leave the target annulus. -/
def Allowed (U : Set V) (r : V → ℝ) (c : V → V) (a : ℝ) (i : V) : Prop :=
  ∀ z ∈ U, c z = i → r z ≤ a

/-- The labels a cluster can inherit from the preceding round. -/
def Attach (G : SimpleGraph V) (l : V → V → ℝ) (U W : Set V) (g : V → K)
    (r : V → ℝ) (c : V → V) (a : ℝ) (i : V) (k : K) : Prop :=
  Allowed U r c (2 * a) i ∧
    ∃ z ∈ U, c z = i ∧ ∃ w ∉ W, G.Adj z w ∧ l z w ≤ a ∧ g w = k

/-- Round invariants. The arrival time of a still unassigned vertex
is clipped to `m+1` after `m` rounds. Keeping the walk certificate in
`Labeled` ensures that the final classes really are branch sets. -/
structure Round (G : SimpleGraph V) (l : V → V → ℝ) (r : V → ℝ)
    (P : Parameters b t) (d : ℝ) (U : Set V) (f : V → K) (c : V → V)
    (m : ℕ) (W : Set V) (g : V → K) (u : V → ℝ) : Prop
    extends Labeled G K W g where
  sub : W ⊆ U
  old : ∀ x ∉ U, g x = f x ∧ u x = 0
  constant : ∀ x ∈ U, ∀ y ∈ U, c x = c y →
    (x ∈ W ↔ y ∈ W) ∧ (x ∉ W → g x = g y) ∧ u x = u y
  clipped : ∀ x ∈ W, u x = m + 1
  rise : ∀ x ∈ U, Allowed U r c (2 * (P.q * d)) (c x) →
    ∀ y, G.Adj x y → l x y ≤ P.q * d → u x ≤ u y + 1
  near : ∀ x ∈ U, x ∉ W → r x ≤ 2 * (P.q * d)
  moved : ∀ x ∉ W, distance G l x (g x) ≤ P.L * d / P.q + m * ((P.q + 1) * d)

/-- At time zero, the old labels and the unassigned set are unchanged. -/
theorem Ready.start (H : Ready G l K r P d U f) (c : V → V) :
    Round G l r P d U f c 0 U f (fun x => if x ∈ U then 1 else 0) := by
  refine ⟨H.toLabeled, Set.Subset.rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => ⟨rfl, ite_eq_right hx⟩
  · intro x hx y hy _
    exact ⟨iff_of_true hx hy, fun h => (h hx).elim, by simp [hx, hy]⟩
  · intro x hx
    simp [hx]
  · intro x hx _ y _ _
    split_ifs <;> norm_num
  · exact fun x hx h => (h hx).elim
  · exact fun x hx => by simpa using H.scale x hx

/-- A label inherited along an actual edge gives a route inside the
new fiber. The old suffix can be reused because labels are permanent. -/
theorem Labeled.extend {W' : Set V} {g' : V → K}
    (H : Labeled G K W g) (sc : Scatters G l U b t d c)
    (sub : W' ⊆ W) (old : ∀ x ∉ W, g' x = g x)
    (fresh : ∀ x ∈ W, x ∉ W' → x ∈ U ∧
      (∀ z ∈ U, c z = c x → z ∉ W' ∧ g' z = g' x) ∧
      ∃ z ∈ U, c z = c x ∧ ∃ w ∉ W, G.Adj z w ∧ g w = g' x) :
    Labeled G K W' g' := by
  have reuse (w : V) (hw : w ∉ W) :
      ∃ p : G.Walk w (g w), Inside {z | z ∉ W' ∧ g' z = g w} p := by
    obtain ⟨p, hp⟩ := H.path w hw
    exact ⟨p, fun z hz => ⟨fun h => (hp _ hz).1 (sub h),
      (old z (hp _ hz).1).trans (hp _ hz).2⟩⟩
  constructor
  · exact fun a => ⟨fun h => (H.fixed a).1 (sub h),
      (old _ (H.fixed a).1).trans (H.fixed a).2⟩
  intro x hx
  by_cases h : x ∈ W
  · obtain ⟨xu, cluster, z, zu, ze, w, hw, e, he⟩ := fresh x h hx
    obtain ⟨p, hp⟩ := sc.link _ xu _ zu ze.symm
    obtain ⟨q, hq⟩ := reuse w hw
    rw [← he]
    refine ⟨p.append (.cons e q), fun a ha => ?_⟩
    rw [Walk.mem_support_append_iff] at ha
    rcases ha with ha | ha
    · exact ⟨(cluster a (hp _ ha).1 (hp _ ha).2).1,
        (cluster a (hp _ ha).1 (hp _ ha).2).2.trans he.symm⟩
    rw [Walk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨(cluster _ zu ze).1, (cluster _ zu ze).2.trans he.symm⟩
    · exact hq a ha
  · rw [old x h]
    exact reuse x h

#print axioms Ready.start
#print axioms Labeled.extend

end GNRS.Steiner
