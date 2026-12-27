import Proofs.Combinatorics.GNRSFanApex
import Proofs.Combinatorics.GNRSFanTrim

/-!
# The two sides of a deleted apex in KTW Step 15

Kawarabayashi, Thomas and Wollan, arXiv:2010.12397,
`secMainLemma_exact.tex`, Steps 13–15. Apply the construction separately
in the two side graphs. These may use the same vertex type with
irrelevant vertices isolated. The hypotheses on a side are the
z-to-rim connection from Step 14 and the layers with their spokes.

The direct case keeps just the apex on the near side. Otherwise the
near side contains every neighbor of the apex and has a cut of order
2k−1. In both cases the entire exit linkage avoids the near side.
-/

namespace GNRS.Fan
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {z : V} {Y J U A B W : Set V} {k : ℕ}

/-- The two ways the cut arises. The alternatives retain the fan
witness in the direct case and the untrimmed linkage otherwise. -/
def Branch (G : SimpleGraph V) (z : V) (Y J U : Set V) (k : ℕ) (A B : Set V) : Prop :=
  (Direct G z Y (2*k) ∧ A = {z} ∧ B = univ) ∨
    (¬ Direct G z Y (2*k) ∧ z ∉ B ∧ G.neighborSet z ⊆ A ∧
      (A ∩ B).ncard = 2*k-1 ∧ A ∩ B ⊆ J \ U ∧ Inside G B (A ∩ B) Y (2*k-1))

/-- Output for one side of Step 15. A and B form the separation.
The vertices W just beyond the cut lie in the inner graph J and
start pairwise disjoint paths to Y. -/
structure Side (G : SimpleGraph V) (z : V) (Y J U : Set V) (k : ℕ)
    (A B W : Set V) : Prop where
  sep : Grid.Separation G A B
  apex : z ∈ A
  rim : Y ⊆ B
  conn : (G.induce A).Connected
  near : A ⊆ insert z (J \ U)
  misses : Disjoint A Y
  branch : Branch G z Y J U k A B
  exits : W ⊆ B \ A
  inner : W ⊆ J \ A
  count : W.ncard = 2*k-1
  adjacent : ∀ w ∈ W, ∃ v ∈ A ∩ B, G.Adj v w
  paths : Inside G (B \ A) W Y (2*k-1)

namespace Side

/-- The order is exactly one or exactly 2k−1. These can coincide. -/
lemma order (h : Side G z Y J U k A B W) :
    (A ∩ B).ncard = 1 ∨ (A ∩ B).ncard = 2*k-1 := by
  rcases h.branch with ⟨_,rfl,rfl⟩ | ⟨_,_,_,eq,_⟩
  · left
    simp
  exact .inr eq

/-- Every vertex of the cut has an actual simple path to z inside A. -/
lemma reaches (h : Side G z Y J U k A B W) (v : V) (hv : v ∈ A ∩ B) :
    ∃ p : (G.induce A).Walk ⟨v,hv.1⟩ ⟨z,h.apex⟩, p.IsPath :=
  h.conn.exists_isPath _ _

/-- Use the original orientation of the linkage in the closed far side. -/
lemma far (h : Side G z Y J U k A B W) : Inside G B W Y (2*k-1) :=
  Inside.mono h.paths sdiff_subset

/-- The reversed linkage is ready for leap augmentation with target W. -/
lemma to_exits (h : Side G z Y J U k A B W) : Grid.Linkage G Y W (2*k-1) :=
  Inside.ambient (Inside.reverse h.paths)

end Side

variable [Fintype V]

/-- Localize the exits by taking one step from the connected near side
inside the untouched layer. This works for both choices of the cut. -/
private lemma finish (layers : Layers G z Y J U (2*k)) (sep : Grid.Separation G A B)
    (za : z ∈ A) (rim : Y ⊆ B) (conn : (G.induce A).Connected)
    (size : (A ∩ B).ncard < 2*k) (branch : Branch G z Y J U k A B)
    (exits : W ⊆ B \ A) (count : W.ncard = 2*k-1)
    (adj : ∀ w ∈ W, ∃ v ∈ A ∩ B, G.Adj v w) (paths : Inside G (B \ A) W Y (2*k-1)) :
    Side G z Y J U k A B W := by
  obtain ⟨near,miss,step⟩ := layers.localize sep size za rim conn
  refine ⟨sep,za,rim,conn,near,miss,branch,exits,?_,count,adj,paths⟩
  intro w hw
  obtain ⟨v,hv,e⟩ := adj w hw
  have away := (exits hw).2
  exact ⟨(step v hv.1 w e).resolve_left (fun eq => away (eq.symm ▸ za)),away⟩

/-- Step 15 on either side of z. If there are 2k direct arms, choose
2k−1 of them. Otherwise use the full cut in the graph with z removed
and delete the first vertex of each of its paths. -/
theorem step15 (hk : 1 ≤ k) (layers : Layers G z Y J U (2*k))
    (path : ∃ y ∈ Y, G.Reachable z y) :
    ∃ A B W, Side G z Y J U k A B W := by
  have arith : 2*k-1+1 = 2*k := by omega
  have more : Layers G z Y J U (2*k-1+1) := arith.symm ▸ layers
  by_cases many : Direct G z Y (2*k)
  · have link : Inside G {z}ᶜ (G.neighborSet z) Y (2*k-1+1) := by
      rw [arith]
      exact inside_of_direct more.off many
    obtain ⟨W,avoid,card,adj,paths⟩ := direct_exit link
    have sep : Grid.Separation G {z} univ :=
      ⟨union_univ _,fun x hx => (hx.2 (mem_univ x)).elim⟩
    refine ⟨{z},univ,W,finish layers sep rfl (subset_univ _) (Disc.point G z)
      ?_ (.inl ⟨many,rfl,rfl⟩) ?_ card ?_ ?_⟩
    · simp only [inter_univ,ncard_singleton]
      omega
    · exact fun w hw => ⟨mem_univ _,avoid hw⟩
    · exact fun w hw => ⟨z,⟨rfl,mem_univ _⟩,adj w hw⟩
    · simpa only [Set.compl_eq_univ_sdiff] using paths
  · have few : ¬ Direct G z Y (2*k-1+1) := by rwa [arith]
    obtain ⟨A,B,h,card,locality,link,miss⟩ := full_cut more path few
    obtain ⟨W,sub,count,adj,paths⟩ := trim card (miss.mono_left inter_subset_left) link
    have branch : Branch G z Y J U k A B :=
      .inr ⟨many,h.apex.2,h.neighbors,card,locality,link⟩
    exact ⟨A,B,W,finish layers h.sep h.apex.1 h.rim h.conn (by omega)
      branch sub count adj paths⟩

/-- The two sides can independently be in either branch. Both use the
same deleted apex and produce the same number of exits. -/
theorem step15_both {G' : SimpleGraph V} {Y' J' U' : Set V}
    (hk : 1 ≤ k) (left : Layers G z Y J U (2*k)) (right : Layers G' z Y' J' U' (2*k))
    (lp : ∃ y ∈ Y, G.Reachable z y) (rp : ∃ y ∈ Y', G'.Reachable z y) :
    ∃ A B W A' B' W', Side G z Y J U k A B W ∧ Side G' z Y' J' U' k A' B' W' := by
  obtain ⟨A,B,W,l⟩ := step15 hk left lp
  obtain ⟨A',B',W',r⟩ := step15 hk right rp
  exact ⟨A,B,W,A',B',W',l,r⟩

#print axioms Branch
#print axioms Side
#print axioms Side.order
#print axioms Side.reaches
#print axioms Side.far
#print axioms Side.to_exits
#print axioms finish
#print axioms step15
#print axioms step15_both
end GNRS.Fan
