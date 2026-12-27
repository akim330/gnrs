import Proofs.Combinatorics.GNRSProblem

/-!
# Suppressing a vertex of degree at most two in a minor model

Delete a vertex and join its two neighbors, if present. For a graph
of minimum degree at least three, no branch of a minor model can consist solely
of the deleted vertex. It must touch three distinct other branches.
Thus a branch containing that vertex also contains a neighbor. Map the
deleted vertex to this neighbor and leave all other vertices in place.

Edges within a branch can collapse under this map. We use Mathlib's
`SimpleGraph.Reachable` and concatenate the resulting walks, including
the empty walk for a collapsed edge. Across branches the images are
disjoint, so the adjacency witnesses survive as genuine edges.
-/

noncomputable section
namespace GNRS.Problem
open SimpleGraph

variable {X Y W : Type*} {F : SimpleGraph X} {G : SimpleGraph Y} {H : SimpleGraph W}

/-- Images of connected sets under a map allowed to collapse edges. -/
theorem connected_range (hF : F.Connected) (f : X → Y)
    (he : ∀ x y, F.Adj x y → f x ≠ f y → G.Adj (f x) (f y)) :
    (G.induce (Set.range f)).Connected := by
  let p : X → Set.range f := fun x => ⟨f x, x, rfl⟩
  have image {x y : X} (q : F.Walk x y) :
      (G.induce (Set.range f)).Reachable (p x) (p y) := by
    induction q with
    | nil => exact .rfl
    | @cons a b c e _ ih =>
      by_cases h : f a = f b
      · have hp : p a = p b := Subtype.ext h
        rwa [hp]
      · have hp : (G.induce (Set.range f)).Adj (p a) (p b) := he a b e h
        exact hp.reachable.trans ih
  obtain ⟨x⟩ := hF.nonempty
  refine (connected_iff_exists_forall_reachable _).mpr ⟨p x, ?_⟩
  rintro ⟨_, y, rfl⟩
  obtain ⟨q⟩ := hF.preconnected x y
  exact image q

/-- Map a model one branch at a time. Edges with distinct images are
preserved; points from different branches must have distinct images. -/
theorem minor_of_images (B : W → Set X)
    (hc : ∀ i, (F.induce (B i)).Connected)
    (ht : ∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, F.Adj x y)
    (p : ∀ i, B i → Y)
    (hd : ∀ i j, i ≠ j → ∀ x y, p i x ≠ p j y)
    (he : ∀ i j (x : B i) (y : B j), F.Adj x.val y.val →
      p i x ≠ p j y → G.Adj (p i x) (p j y)) : Minor H G := by
  refine ⟨fun i => Set.range (p i), ?_, ?_, ?_⟩
  · exact fun i => connected_range (hc i) (p i) (he i i)
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hd i j hij x y hy.symm
  · intro i j e
    obtain ⟨x, hx, y, hy, hxy⟩ := ht i j e
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, _, ⟨⟨y, hy⟩, rfl⟩,
      he i j _ _ hxy (hd i j e.ne _ _)⟩

/-- An injective edge-preserving map transports any minor model. -/
theorem Minor.injective_map (hm : Minor H F) (f : X → Y) (hf : Function.Injective f)
    (he : ∀ x y, F.Adj x y → G.Adj (f x) (f y)) : Minor H G := by
  obtain ⟨B, hc, hd, ht⟩ := hm
  refine minor_of_images B hc ht (fun _ x => f x.val) ?_ (fun _ _ _ _ e _ => he _ _ e)
  intro i j hij x y heq
  exact Set.disjoint_left.mp (hd i j hij) x.property ((hf heq).symm ▸ y.property)

/-- Conditions on a graph after suppressing `d`. The map `ι` identifies
the retained vertices with vertices of the original graph. Extra edges
in the new graph cause no difficulty for a minor model. -/
structure Suppression (F : SimpleGraph X) (G : SimpleGraph Y) (ι : Y → X) (d : X) : Prop where
  kept : ∀ x, x ≠ d → ∃ y, ι y = x
  old : ∀ a b, F.Adj (ι a) (ι b) → G.Adj a b
  fill : ∀ a b, a ≠ b → F.Adj d (ι a) → F.Adj d (ι b) → G.Adj a b
  degree : ∀ a b c, F.Adj d a → F.Adj d b → F.Adj d c → a = b ∨ a = c ∨ b = c

/-- Three distinct adjacent vertices at each vertex of a minor. -/
def ThreeNeighbors (H : SimpleGraph W) : Prop :=
  ∀ i, ∃ a b c, H.Adj i a ∧ H.Adj i b ∧ H.Adj i c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

namespace Suppression
variable {ι : Y → X} {d : X} (s : Suppression F G ι d) {k : ℕ}
include s

/-- No branch with three distinct neighbors is the singleton deleted
vertex. Each of the three neighbors must supply a different point. -/
lemma survives_of_three (h : ThreeNeighbors H) (B : W → Set X)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ht : ∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, F.Adj x y)
    (i : W) : ∃ x ∈ B i, x ≠ d := by
  by_contra! he
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := h i
  have neighbor (j) (hj : H.Adj i j) : ∃ y ∈ B j, F.Adj d y := by
    obtain ⟨x,hx,y,hy,hxy⟩ := ht i j hj
    exact ⟨y,hy,he x hx ▸ hxy⟩
  obtain ⟨x, hx, ex⟩ := neighbor a ha
  obtain ⟨y, hy, ey⟩ := neighbor b hb
  obtain ⟨z, hz, ez⟩ := neighbor c hc
  rcases s.degree x y z ex ey ez with rfl | rfl | rfl
  · exact Set.disjoint_left.mp (hd a b hab) hx hy
  · exact Set.disjoint_left.mp (hd a c hac) hx hz
  · exact Set.disjoint_left.mp (hd b c hbc) hy hz

omit s in
lemma three_clique (hk : 4 ≤ k) : ThreeNeighbors (⊤ : SimpleGraph (Fin k)) := by
  intro i
  have many : 2 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp many
  exact ⟨a,b,c,(top_adj _ _).mpr (Finset.mem_erase.mp ha).1.symm,
    (top_adj _ _).mpr (Finset.mem_erase.mp hb).1.symm,
    (top_adj _ _).mpr (Finset.mem_erase.mp hc).1.symm,hab,hac,hbc⟩

/-- A branch of a clique model can never be the singleton `{d}`.
Three other branches give three distinct neighbors of that singleton. -/
lemma survives (hk : 4 ≤ k) (B : Fin k → Set X)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ht : ∀ i j, (⊤ : SimpleGraph (Fin k)).Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, F.Adj x y)
    (i : Fin k) : ∃ x ∈ B i, x ≠ d :=
  s.survives_of_three (three_clique hk) B hd ht i

/-- A vertex in a surviving branch is represented either by itself or by
a neighbor within the branch, the latter only for the deleted point. -/
lemma representative {B : Set X} (hB : (F.induce B).Connected)
    (h : ∃ z ∈ B, z ≠ d) (x : B) :
    ∃ y : Y, ι y ∈ B ∧ (ι y = x.val ∨ (x.val = d ∧ F.Adj d (ι y))) := by
  by_cases hd : x.val = d
  · obtain ⟨z, hz, hz'⟩ := h
    have hne : x ≠ (⟨z, hz⟩ : B) := fun he => hz' ((congrArg Subtype.val he).symm.trans hd)
    obtain ⟨w, hw⟩ := (hB.preconnected x _).nonempty_neighborSet_left hne
    have he : F.Adj d w.val := hd ▸ (show F.Adj x.val w.val from hw)
    obtain ⟨y, hy⟩ := s.kept w.val he.ne.symm
    exact ⟨y, hy.symm ▸ w.property, .inr ⟨hd, hy.symm ▸ he⟩⟩
  · obtain ⟨y, hy⟩ := s.kept x.val hd
    exact ⟨y, hy.symm ▸ x.property, .inl hy⟩

/-- Suppression preserves every minor with at least three neighbors
at each of its own vertices. -/
theorem preserves (hh : ThreeNeighbors H) (hm : Minor H F) : Minor H G := by
  obtain ⟨B, hc, hd, ht⟩ := hm
  choose p hmem hp using fun i =>
    s.representative (hc i) (s.survives_of_three hh B hd ht i)
  refine minor_of_images B hc ht p ?_ ?_
  · intro i j hij x y heq
    have h := hmem i x
    rw [heq] at h
    exact Set.disjoint_left.mp (hd i j hij) h (hmem j y)
  · intro i j x y e hne
    rcases hp i x with hx | ⟨hx, hx'⟩
    · rcases hp j y with hy | ⟨hy, hy'⟩
      · apply s.old
        rwa [hx, hy]
      · apply s.fill _ _ hne _ hy'
        rw [hx, ← hy]
        exact e.symm
    · rcases hp j y with hy | ⟨hy, hy'⟩
      · apply s.fill _ _ hne hx'
        rw [hy, ← hx]
        exact e
      · exact (e.ne (hx.trans hy.symm)).elim

/-- Suppressing a vertex of degree at most two cannot destroy any
clique minor of order at least four. -/
theorem clique (hk : 4 ≤ k) (hm : Minor (⊤ : SimpleGraph (Fin k)) F) :
    Minor (⊤ : SimpleGraph (Fin k)) G :=
  s.preserves (three_clique hk) hm

end Suppression

#print axioms connected_range
#print axioms minor_of_images
#print axioms Minor.injective_map
#print axioms Suppression.survives_of_three
#print axioms Suppression.three_clique
#print axioms Suppression.preserves
#print axioms Suppression.survives
#print axioms Suppression.representative
#print axioms Suppression.clique

end GNRS.Problem
