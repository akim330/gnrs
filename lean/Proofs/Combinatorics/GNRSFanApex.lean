import Proofs.Combinatorics.GNRSFanDirect
import Proofs.Combinatorics.GNRSFanLocal
import Proofs.Combinatorics.GNRSFanMap
import Proofs.Combinatorics.GNRSFanRestore
import Proofs.Combinatorics.GNRSFanSeparator

/-!
# Applying the separator to the neighbors of a deleted apex

In Step 15, first delete z and work in the induced graph on its
complement. This lets us use exactly the absence of a fan with
m+1 arms. After putting z back, Step 14 excludes an empty cut.
The layer argument then excludes the small-cut case of `sep1-2`.
-/

namespace GNRS.Fan
open SimpleGraph Set
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {z : V} {Y J U A B : Set V} {m : ℕ}

/-- A restored separation in the branch with fewer than m+1 direct
arms. All the neighbors of z are on the connected near side. -/
structure ApexCut (G : SimpleGraph V) (z : V) (Y A B : Set V) : Prop where
  sep : Grid.Separation G A B
  apex : z ∈ A \ B
  neighbors : G.neighborSet z ⊆ A
  rim : Y ⊆ B
  conn : (G.induce A).Connected

/-- At least one layer puts the apex and the rim on strictly opposite
sides. Consequently the apex is not a rim vertex. -/
lemma Layers.off (layers : Layers G z Y J U (m+1)) : z ∉ Y := by
  obtain ⟨_,_,each⟩ := layers
  obtain ⟨_,_,D,E,_,_,inside,outside,_⟩ := each 0
  exact fun h => inside.2 (outside h).1

/-- The path from Step 14 forces a nonempty cut. This fact is essential
when the smaller alternative in `sep1-2` has cut contained in Y. -/
lemma ApexCut.hit (h : ApexCut G z Y A B) (path : ∃ y ∈ Y, G.Reachable z y) :
    (A ∩ B).Nonempty := by
  obtain ⟨y,hy,⟨p⟩⟩ := path
  by_contra empty
  have reach : y ∈ A := by
    refine Disc.propagate p.connected_induce_support (P := fun v => v ∈ A)
      p.start_mem_support h.apex.1 ?_ p.end_mem_support
    intro a _ b _ e ha
    by_contra out
    have cov : b ∈ A ∪ B := h.sep.cover.symm ▸ mem_univ b
    exact h.sep.apart a ⟨ha,fun ab => empty ⟨a,ha,ab⟩⟩ b ⟨cov.resolve_left out,out⟩ e
  exact empty ⟨y,reach,h.rim hy⟩

/-- Apply `sep1-2` in G − z and transfer its two alternatives, including
the linkage, to the original vertex type. -/
theorem deleted [Fintype V] (hz : z ∉ Y) (few : ¬ Direct G z Y (m+1)) :
    ∃ A B, ApexCut G z Y A B ∧ Inside G B (A ∩ B) Y (A ∩ B).ncard ∧
      ((A ∩ B).ncard = m ∨ (A ∩ B).ncard < m ∧ A ∩ B ⊆ Y) := by
  have no : ¬ Inside G {z}ᶜ (G.neighborSet z) Y (m+1) :=
    fun link => few (direct_of_inside link)
  obtain ⟨P,Q,h,link,cases⟩ := sep1_2_rooted no
  let A := insert z (Subtype.val '' P)
  let B := Subtype.val '' Q
  obtain ⟨sep,conn,nbr,apex,eq⟩ := restore h.sep h.left h.root
  have card : (A ∩ B).ncard = (P ∩ Q).ncard := by
    rw [eq,ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨A,B,⟨sep,apex,nbr,restore_right hz h.right,conn⟩,?_,?_⟩
  · rw [card]
    exact Inside.lift link eq.symm.subset
  rw [card]
  refine cases.imp_right fun small => ⟨small.1,?_⟩
  rw [eq]
  rintro _ ⟨v,hv,rfl⟩
  exact small.2 hv

/-- If a direct fan is unavailable, the restored cut has the requested
size. All its vertices are strictly inside J, off the boundary U.
The linkage is in the actual far side of the restored separation. -/
theorem full_cut [Fintype V] (layers : Layers G z Y J U (m+1))
    (path : ∃ y ∈ Y, G.Reachable z y) (few : ¬ Direct G z Y (m+1)) :
    ∃ A B, ApexCut G z Y A B ∧ (A ∩ B).ncard = m ∧
      A ∩ B ⊆ J \ U ∧ Inside G B (A ∩ B) Y m ∧ Disjoint A Y := by
  obtain ⟨A,B,h,link,cases⟩ := deleted layers.off few
  have size : (A ∩ B).ncard < m+1 := by
    rcases cases with eq | lt
    · exact Nat.lt_succ_of_le eq.le
    exact Nat.lt_succ_of_le lt.1.le
  obtain ⟨loc,away,_⟩ := layers.localize h.sep size h.apex.1 h.rim h.conn
  have eq : (A ∩ B).ncard = m := by
    apply cases.resolve_right
    obtain ⟨v,hv⟩ := h.hit path
    exact fun small => Set.disjoint_left.mp away hv.1 (small.2 hv)
  refine ⟨A,B,h,eq,?_,eq ▸ link,away⟩
  exact fun v hv => (loc hv.1).resolve_left (fun e => h.apex.2 (e ▸ hv.2))

#print axioms Layers.off
#print axioms ApexCut.hit
#print axioms deleted
#print axioms full_cut
end GNRS.Fan
