import Proofs.Combinatorics.GNRSEarSeed

/-!
# One cross-free end suffices

At a specified end of the planar ladder, use the innermost two
paths to select a nonempty arc, 2k+2 paths for rerouting, and k+2
paths to protect the disk. Together these give a safe peel.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S D : Set V} {L A B O : List V} {k : ℕ}

/-- Number of bars required at one end of the ladder. -/
def width (k : ℕ) := 2*k+2+2+(k+2)

theorem Sector.step [Finite V] (h : Sector G S L (B ++ A) O D)
    (s : Ladder G S (nodes L) A B (width k)) (bars : s.tracks ⊆ D)
    (hk : 4 ≤ k) (absent : ¬ Crooked G S L.get k) : Step G S L k := by
  have nd := (h.order.nodup_iff.mp h.nd).sublist (List.sublist_append_left ..)
  obtain ⟨nb,na,_⟩ := List.nodup_append'.mp nd
  obtain ⟨A₁,A₂,B₂,B₁,ae,be,r,t,sr,st,sep⟩ := s.cut na nb (by omega)
  have n₁ : A₁.Nodup := (List.nodup_append'.mp (ae ▸ na)).1
  have n₂ : B₁.Nodup := (List.nodup_append'.mp (be ▸ nb)).2.1
  obtain ⟨w,X,T,ambi,arc,core,sub,near,c⟩ := r.prepare n₁ n₂ (A₂ ++ O ++ B₂) (A₂ ++ B₂)
  have localEnd : Sector G S L (B₂ ++ w.core ++ A₂) O D := by
    simpa only [core,ae,be,List.append_assoc] using h
  have f := localEnd.fence t (st.trans bars) hk absent c.inner ambi arc
  have old : nodes w.Y ⊆ nodes w.O := by
    rw [ambi,arc,nodes_append,nodes_append,nodes_append]
    exact Set.union_subset_union subset_union_left Subset.rfl
  have outside : r.tracks ⊆ D \ ⋃ i, t.bar i :=
    fun _ v => ⟨bars (sr v),Set.disjoint_left.mp sep v⟩
  exact f.step (c.seed f old (sub.trans outside) (fun i => (near i).trans outside))
    hk (by rw [Fintype.card_fin])

#print axioms width
#print axioms Sector.step
end GNRS.Ear
