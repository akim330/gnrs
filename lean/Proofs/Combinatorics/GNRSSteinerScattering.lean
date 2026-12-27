import Proofs.Combinatorics.GNRSSteinerShortcuts
import Proofs.Combinatorics.GNRSSteinerContraction

/-!
# Deterministic Steiner point removal in graphs excluding a clique

Combine the buffered construction (adapted from Chang et al.,
arXiv:2308.00555, §§3–4) with the terminal assignment. The scattering
input is obtained internally for every free set, including disconnected
sets. The constant depends only on the order of the forbidden clique.

The final graph contracts connected fibers, fixes terminal names and
weights every surviving edge by its original terminal distance. This is
the version used for a component of the planar base in §11 of
`Papers/gnrs-article.tex`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem

universe u

variable {V : Type u} {G : SimpleGraph V} {l : V → V → ℝ}
  {S : Set V} {x y : V} {a : ℝ} {h : ℕ}

/-- Keep exactly the edges internal to the indicated set. The other
vertices are isolated, so no path starting inside can escape. -/
def internal (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.2, e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem internal_excludes (S : Set V) (ex : ¬ Minor (⊤ : SimpleGraph (Fin h)) G) :
    ¬ Minor (⊤ : SimpleGraph (Fin h)) (internal G S) := by
  rintro ⟨B, conn, disj, touch⟩
  refine ex ⟨B, fun i => (conn i).mono ?_, disj, ?_⟩
  · exact fun _ _ e => e.1
  · intro i j e
    obtain ⟨v, hv, w, hw, adj⟩ := touch i j e
    exact ⟨v, hv, w, hw, adj.1⟩

theorem internal_lengths (S : Set V) (hl : Lengths G l) : Lengths (internal G S) l :=
  ⟨fun _ _ e => hl.pos _ _ e.1, fun _ _ e => hl.symm _ _ e.1⟩

/-- Transfer a walk into the restricted graph with the same cost. -/
theorem Inside.internal_walk (l : V → V → ℝ) {p : G.Walk x y} (hp : Inside S p) :
    ∃ q : (internal G S).Walk x y, Signed.cost l q = Signed.cost l p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x v y e p ih =>
    have h : Inside S p := fun _ hz => hp _ (p.support_subset_support_cons e hz)
    obtain ⟨q, hq⟩ := ih h
    exact ⟨.cons ⟨e, hp.left, h.left⟩ q, congrArg (l x v + ·) hq⟩

/-- Return a replacement walk to the original graph, preserving all
visited vertices and their order. -/
theorem external_walk (l : V → V → ℝ) (hx : x ∈ S) (p : (internal G S).Walk x y) :
    ∃ q : G.Walk x y, Inside S q ∧ q.support = p.support ∧
      Signed.cost l q = Signed.cost l p := by
  induction p with
  | nil => exact ⟨.nil, inside_nil G hx, rfl, rfl⟩
  | @cons x v y e p ih =>
    obtain ⟨q, hq, eq, lq⟩ := ih e.2.2
    have adj : G.Adj x v := e.1
    exact ⟨.cons adj q, hq.cons adj hx, congrArg (x :: ·) eq, congrArg (l x v + ·) lq⟩

/-- The scattering hypothesis on *every* induced subgraph, with no
assumption on lengths other than positivity and symmetry on edges. -/
theorem scattering [Fintype V] (gc : G.Connected) (hl : Lengths G l)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin h)) G) :
    Scattering G l (scatteringCount h : ℝ) (scatteringCount h) := by
  intro U d hd
  obtain ⟨c, same, route⟩ := shortcuts (internal_lengths U hl) hd (internal_excludes U ex)
  have within (x) (hx : x ∈ U) (y) (e : c x = c y) :
      ∃ p : G.Walk x y, Inside {z | z ∈ U ∧ c z = c x} p ∧ Signed.cost l p ≤ d := by
    obtain ⟨q, hq, lq⟩ := same x y e
    obtain ⟨p, hp, eq, lp⟩ := external_walk l hx q
    exact ⟨p, fun z hz => ⟨hp z hz, hq z (by rwa [← eq])⟩, lp.trans_le lq⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x hx y _ e
    obtain ⟨p, hp, _⟩ := within x hx y e
    exact ⟨p, hp⟩
  · intro x hx y _ e
    obtain ⟨p, _, lp⟩ := within x hx y e
    exact (hl.dist_le gc p).trans lp
  · intro x y p hp lp
    obtain ⟨q, lq⟩ := hp.internal_walk l
    obtain ⟨r, I, lr, cnt, cover⟩ := route x y q (lq.trans_le lp)
    obtain ⟨w, hw, eq, lw⟩ := external_walk l hp.left r
    exact ⟨w, I, hw, lw.trans_le lr, cnt, fun z hz => cover z (by rwa [← eq])⟩

/-- Deterministic terminal-preserving Steiner point removal. The same
factor works for all sizes, all weightings and all nonempty terminal sets
in the class excluding a fixed clique minor. -/
theorem steiner_removal (h : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.Connected → ¬ Minor (⊤ : SimpleGraph (Fin h)) G →
      ∀ l : V → V → ℝ, Lengths G l → ∀ K : Set V, K.Nonempty →
        ∃ f : V → K, Contracts G l K B f := by
  have pos : 1 ≤ (scatteringCount h : ℝ) := by exact_mod_cast count_pos h
  obtain ⟨B, hb, contract⟩ := terminal_contractions.{u} _ pos (scatteringCount h)
  exact ⟨B, hb, fun V _ G gc ex l hl => contract V G gc l hl (scattering gc hl ex)⟩

/-- The result for an arbitrary fixed finite excluded minor. -/
theorem excluded_removal {W : Type*} [Fintype W] (H : SimpleGraph W) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.Connected → ¬ Minor H G →
      ∀ l : V → V → ℝ, Lengths G l → ∀ K : Set V, K.Nonempty →
        ∃ f : V → K, Contracts G l K B f := by
  obtain ⟨B, hb, contract⟩ := steiner_removal.{u} (Fintype.card W)
  exact ⟨B, hb, fun V _ G gc ex => contract V G gc (fun m => ex (minor_of_clique m))⟩

#print axioms internal_excludes
#print axioms internal_lengths
#print axioms Inside.internal_walk
#print axioms external_walk
#print axioms scattering
#print axioms steiner_removal
#print axioms excluded_removal

end GNRS.Steiner
