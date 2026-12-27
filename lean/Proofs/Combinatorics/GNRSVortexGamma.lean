import Proofs.Combinatorics.GNRSVortexHub
import Proofs.Combinatorics.GNRSVortexCutGraph
import Proofs.Combinatorics.GNRSVortexCotree

/-!
# The planar complement of the actual retained graph

Apply the switch count along the ordered cotree and then the exact
pruning comparison. The single boundary component of Γ contains
all flags based at retained vertices. Distinct other vertices give
distinct components, each with all its flags.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Sum

namespace FlagMap
variable {I W : Type*} [Finite I] [Nonempty I] [Finite W] {G : SimpleGraph W}
  (D : FlagMap G I) {K : Set W} {R S : Set (Sym2 W)} {L : List I}

/-- Combining the two edge counts leaves no genus term in the
complement. The original Euler identity was needed to bound J,
but the following assertion needs only the ordered cotree. -/
lemma preserve_cotree (gc : G.Connected) (hk : K.Nonempty)
    (sub : R ⊆ S) (inside : S ⊆ G.edgeSet)
    (kept : ∀ u v, s(u, v) ∈ R → u ∈ K ∧ v ∈ K)
    (prune : Kᶜ.ncard + R.ncard = S.ncard)
    (joins : D.Joins ∅ L) (eq : D.selected L = G.edgeSet \ S)
    (all : ∀ i j, D.dual (D.selected L) i j) :
    D.Plane R ∧ ∀ i j, D.place R i = D.place R j ↔
      D.tail i = D.tail j ∨ D.tail i ∈ K ∧ D.tail j ∈ K := by
  apply D.preserve gc hk sub inside kept prune (D.single_boundary inside joins eq all)
  have h := D.count_cotree joins all
  rw [eq] at h
  have hc := Set.ncard_sdiff_add_ncard_of_subset inside
  omega

end FlagMap

namespace Forest

variable {V P I : Type*} [Fintype V] [Finite P] [Finite I] [Nonempty I]
  {G F : SimpleGraph V} {Y T : Set V} {l : V → V → ℝ} {π : T → P}
  (A : Forest G F Y T l) (D : FlagMap (auxiliary F Y T π) I)
  {B : SimpleGraph (Y ⊕ P)} {J : Set (Sym2 (Y ⊕ P))} {L : List I}

local notation "U" => A.keep π B J
local notation "R" => A.gamma π B J
local notation "K" => A.retained (P := P) (A.keep π B J)

variable (ho : (A.poles π).graph ≤ B) (hb : B ≤ auxiliary F Y T π) (ht : B.IsTree)
  (hj : J ⊆ (auxiliary F Y T π).edgeSet \ B.edgeSet)
  (joins : D.Joins ∅ L) (eq : D.selected L = (auxiliary F Y T π).edgeSet \ (B.edgeSet ∪ J))
  (all : ∀ i j, D.dual (D.selected L) i j)

include ho hb ht hj joins eq all

/-- The graph before pruning is the tree together with J. The
retained graph uses exactly its edges inside K. -/
theorem gamma_data :
    D.Plane R ∧ ∀ i j, D.place R i = D.place R j ↔
      D.tail i = D.tail j ∨ D.tail i ∈ K ∧ D.tail j ∈ K := by
  let H := B ⊔ fromEdgeSet J
  have hs : H.edgeSet = B.edgeSet ∪ J := by
    rw [show H = B ⊔ fromEdgeSet J from rfl, edgeSet_sup, edgeSet_fromEdgeSet]
    congr 1
    ext e
    exact ⟨fun h => h.1, fun h => ⟨h, (auxiliary F Y T π).not_isDiag_of_mem_edgeSet (hj h).1⟩⟩
  have inside : H.edgeSet ⊆ (auxiliary F Y T π).edgeSet := by
    rw [hs]
    exact Set.union_subset (edgeSet_mono hb) (hj.trans Set.sdiff_subset)
  have hk : (K).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_, (A.pruned π B J ho).roots _ ((A.poles π).fixed (D.tail i))⟩
  have kept := A.mem_gamma π B J ho hj
  exact D.preserve_cotree (ht.connected.mono hb) hk
    (Descent.Pruned.kept_subset kept) inside
    (fun x y h => ⟨((kept x y).mp h).1, ((kept x y).mp h).2.1⟩)
    ((A.pruned π B J ho).count kept) joins (by rw [hs]; exact eq) all

/-- The retained edges give a spherical Euler complement. -/
theorem gamma_plane : D.Plane R :=
  (A.gamma_data D ho hb ht hj joins eq all).1

/-- Precisely the retained vertices are identified by the new
boundary, and no two discarded vertices are identified. -/
theorem gamma_place (i j : I) :
    D.place R i = D.place R j ↔ D.tail i = D.tail j ∨ D.tail i ∈ K ∧ D.tail j ∈ K :=
  (A.gamma_data D ho hb ht hj joins eq all).2 i j

#print axioms FlagMap.preserve_cotree
#print axioms gamma_data
#print axioms gamma_plane
#print axioms gamma_place

end Forest
end GNRS.Vortex
