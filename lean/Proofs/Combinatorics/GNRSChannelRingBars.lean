import Proofs.Combinatorics.GNRSChannelRingAppend
import Proofs.Combinatorics.GNRSChannelRingLadder
import Proofs.Combinatorics.GNRSChannelRingReflect
import Proofs.Combinatorics.GNRSChannelRingShores

/-!
# Attaching a strip tile in either orientation

The used paths lie in interior bars, so they meet neither flank
of the strip. After a quarter turn, those flanks become the lower
and upper horizontal sides of the row.
-/

namespace GNRS.Tiles.Ladder
open SimpleGraph Set Disc List Depth.Strip
open GNRS.Strip (Corners)

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {c : Corners V}
  {l r d t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}
  {L M N : Set V} {P : List V} {x y : ℕ → V}

/-- Both flanks contain their endpoints but no interior bank labels. -/
def flanks (c : Corners V) := shores c.b c.W c.c c.r c.N c.a

theorem turn : c.rim ~r four c.b c.W c.c c.O c.r c.N c.a c.U := by
  simpa [Corners.rim,four] using (List.isRotated_append (l := c.a :: c.U)
    (l' := c.b :: (c.W ++ c.c :: (c.O ++ c.r :: c.N))))

theorem free (h : Ladder G S c l r pin bar) (lt : l < t) (tr : t < r) :
    Disjoint (bar t) (flanks c) := by
  have clean : Disjoint (nodes c.U ∪ nodes c.O) (flanks c) := by
    have n : (c.a :: (c.U ++ (Depth.segment c.b c.W c.c ++
        (c.O ++ c.r :: c.N)))).Nodup := by
      simpa [Corners.rim,four,Depth.segment] using h.frame.nd
    apply Set.disjoint_left.mpr
    intro v m p
    have r := n.of_cons.of_append_right
    have e : v ≠ c.a := by
      intro eq
      apply (List.nodup_cons.mp n).1
      rw [← eq]
      rcases m with u|u
      · exact List.mem_append_left _ u
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ u))
    have z : v ∈ Depth.segment c.b c.W c.c ∨ v ∈ c.r :: c.N := by
      rcases p with w|w
      · exact .inl w
      exact .inr (List.mem_cons.mpr ((List.mem_cons.mp w).imp_right fun u =>
        (List.mem_append.mp u).resolve_right fun g => e (List.mem_singleton.mp g)))
    rcases m with u|u
    · exact n.of_cons.disjoint u (z.elim (List.mem_append_left _) fun w =>
        List.mem_append_right _ (List.mem_append_right _ w))
    rcases z with w|w
    · exact r.disjoint w (List.mem_append_left _ u)
    exact r.of_append_right.disjoint u w
  apply Set.disjoint_left.mpr
  intro z m p
  have b : z ∈ nodes c.rim := by
    rw [rotated_nodes (turn (c := c))]
    exact shores_sub p
  exact Set.disjoint_left.mp clean (((h.thread _ lt tr).ends z m b).imp
    (fun e => e.symm ▸ h.high _ lt tr) (fun e => e.symm ▸ h.low _ lt tr)) p

/-- Align a strip with the particular seam and endpoint names
already fixed by its two neighbors. The output includes the
actual patch used for adjoining the tile. -/
theorem forward [Finite V] (h : Ladder G S c l r pin bar) (p : ℕ → ℕ)
    (valid : ∀ i ≤ d, l < p i ∧ p i < r)
    (inj : ∀ i ≤ d, ∀ j ≤ d, i ≠ j → p i ≠ p j)
    (same : Depth.Surface.Same c.rim P)
    (left : nodes (Depth.segment c.a c.U c.b) = L)
    (right : nodes (Depth.segment c.c c.O c.r) = M)
    (src : ∀ i ≤ d, pin true (p i) = x i) (dst : ∀ i ≤ d, pin false (p i) = y i) :
    ∃ F, Disc.Patch G S P F ∧ ∃ A : Rails (tile G S P) S L M d x y,
      A.TightL ∧ A.TightR ∧ ∀ i ≤ d, nodes (A.path i) ⊆ bar (p i) ∧
        Disjoint (nodes (A.path i)) (flanks c) := by
  obtain ⟨F,hf⟩ := h.patch
  obtain ⟨_,f⟩ := hf.reorder same
  obtain ⟨B,a,b,u⟩ := h.rails p valid inj
  have e := (tile_same G S same).le
  refine ⟨_,f,B.adapt e left right src dst,Rails.adapt_left a _ _ _ _ _,
    Rails.adapt_right b _ _ _ _ _,fun i hi => ⟨u _ hi,?_⟩⟩
  exact (h.free (valid i hi).1 (valid i hi).2).mono_left (u _ hi)

/-- When the strip is used in reverse, reverse every path.
This does not change any of the support tests. -/
theorem backward [Finite V] (h : Ladder G S c l r pin bar) (p : ℕ → ℕ)
    (valid : ∀ i ≤ d, l < p i ∧ p i < r)
    (inj : ∀ i ≤ d, ∀ j ≤ d, i ≠ j → p i ≠ p j)
    (same : Depth.Surface.Same c.rim P)
    (left : nodes (Depth.segment c.c c.O c.r) = L)
    (right : nodes (Depth.segment c.a c.U c.b) = M)
    (src : ∀ i ≤ d, pin false (p i) = x i) (dst : ∀ i ≤ d, pin true (p i) = y i) :
    ∃ F, Disc.Patch G S P F ∧ ∃ A : Rails (tile G S P) S L M d x y,
      A.TightL ∧ A.TightR ∧ ∀ i ≤ d, nodes (A.path i) ⊆ bar (p i) ∧
        Disjoint (nodes (A.path i)) (flanks c) := by
  obtain ⟨F,f,A,l,r,u⟩ := h.forward p valid inj same right left dst src
  obtain ⟨a,b⟩ := A.tight_flip l r
  refine ⟨F,f,A.flip,a,b,?_⟩
  intro i hi
  simp only [Rails.flip,nodes_reverse]
  exact u i hi

#print axioms turn
#print axioms free
#print axioms forward
#print axioms backward
end GNRS.Tiles.Ladder
