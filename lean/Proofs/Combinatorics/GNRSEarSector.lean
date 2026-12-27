import Proofs.Combinatorics.GNRSEarGuard

/-!
# A cross-free end of the ladder gives a safe local graph

A sector contains a contiguous interval of the original rim, excludes
the opposite interval, and every outside vertex can still reach that
opposite interval outside the sector. With k+2 outer guards, any set
meeting only guards hit by three vertices avoids at least k-1 guards.
A single exit would produce a crooked transaction of order at least k.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S D : Set V}
    {L I C A B O : List V} {k : ℕ} {w : Arcs V}

/-- A local society occupying one end of the ladder. -/
structure Sector (G : SimpleGraph V) (S : Set V) (L I O : List V) (D : Set V) : Prop where
  nd : L.Nodup
  order : L ~r (I ++ O)
  rim : nodes L ⊆ S
  robust : Robust G S (nodes L)
  sub : D ⊆ S
  inside : nodes I ⊆ D
  off : Disjoint D (nodes O)
  exits : Exits G S D (nodes L)
  clear : Clear G D I

namespace Sector

lemma rim_eq (h : Sector G S L I O D) : nodes L = nodes I ∪ nodes O :=
  (rotated_nodes h.order).trans nodes_append

lemma near (h : Sector G S L I O D) : D ∩ nodes L ⊆ nodes I :=
  fun _ m => (h.rim_eq ▸ m.2 : _ ∈ nodes I ∪ nodes O).resolve_right
    (Set.disjoint_left.mp h.off m.1)

lemma far (h : Sector G S L I O D) : nodes L \ D ⊆ nodes O :=
  fun _ m => (h.rim_eq ▸ m.1 : _ ∈ nodes I ∪ nodes O).resolve_left
    (fun i => m.2 (h.inside i))

theorem safe [Finite V] (h : Sector G S L (B ++ C ++ A) O D)
    (r : Ladder G S (nodes L) A B (k+2)) (bars : r.tracks ⊆ D)
    (hk : 4 ≤ k) (absent : ¬ Crooked G S L.get k) :
    Safe G S D (nodes C) r.bar := by
  intro X sub conn start U small limit x hx y sy e
  by_contra out
  obtain ⟨z,xz,cz⟩ := start
  have rz : z ∈ nodes L := by
    rw [h.rim_eq]
    exact .inl (List.mem_append_left _ (List.mem_append_right _ cz))
  obtain ⟨u,⟨xu,ru⟩,v,hv,W,sw,path⟩ :=
    exit_thread h.sub h.exits sub conn ⟨z,xz,rz⟩ hx sy e out
  obtain ⟨J,count,free⟩ := untouched r.apart small
  rw [Fintype.card_fin] at count
  have size : k ≤ Fintype.card J + 1 := by rw [Fintype.card_coe]; omega
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have off (i : J) : Disjoint X (r.bar i) := by
    by_contra bad
    obtain ⟨t,ut,bt⟩ := limit _ (Set.not_disjoint_iff_nonempty_inter.mp bad)
    exact Set.disjoint_left.mp (free _ i.property) ut bt
  have away (i : J) : Disjoint W (r.bar i) := by
    rw [Set.disjoint_left]
    intro t wt bt
    exact (sw wt).elim (fun xt => Set.disjoint_left.mp (off i) xt bt)
      (fun sd => sd.2 (bars (r.support _ bt)))
  have ord (i : J) := guard_order h.order h.nd h.clear r bars sub conn xz cz xu
    (h.near ⟨sub xu,ru⟩) (h.far hv) i.val (off i)
  exact absent ((crossing h.nd path (fun i : J => r.x i) (fun i => r.y i)
    (fun i => r.bar i) (fun i => r.path i) (fun i j ne =>
      r.apart _ _ (fun e => ne (Subtype.ext e))) away ord).thin hk size)

theorem fence [Finite V] (h : Sector G S L (B ++ w.core ++ A) O D)
    (r : Ladder G S (nodes L) A B (k+2)) (bars : r.tracks ⊆ D)
    (hk : 4 ≤ k) (absent : ¬ Crooked G S L.get k)
    (inner : w.W ≠ []) (ambient : w.O = A ++ O ++ B) (localArc : w.Y = A ++ B) :
    Fence G S L w D r.bar := by
  have rot : (B ++ w.core ++ A) ++ O ~r w.core ++ w.O := by
    simpa [ambient,List.append_assoc] using
      (List.isRotated_append (l := B) (l' := w.core ++ A ++ O))
  have localRot : (B ++ w.core ++ A) ~r w.rim w.Y := by
    refine List.IsRotated.trans ?_ (w.initial w.Y).symm
    simpa [localArc,List.append_assoc] using
      (List.isRotated_append (l := B) (l' := w.core ++ A))
  have n := (h.order.nodup_iff.mp h.nd).sublist (List.sublist_append_left ..)
  refine ⟨h.nd,(h.order.trans rot).trans (w.initial _).symm,h.rim,h.robust,inner,h.sub,
    by rw [← rotated_nodes localRot]; exact h.inside,?_,h.clear.rotated localRot,
    localRot.nodup_iff.mp n,?_,fun i => (r.path i).conn,
    fun i => (r.support i).trans bars,?_,h.safe r bars hk absent⟩
  · rintro x ⟨o,d⟩
    rw [ambient,nodes_append,nodes_append] at o
    rw [localArc,nodes_append]
    exact o.imp_left (fun u => u.resolve_right (Set.disjoint_left.mp h.off d))
  · intro x m
    have all : x ∈ nodes (B ++ w.core ++ A) :=
      List.mem_append_left _ (List.mem_append_right _ m)
    refine ⟨h.inside all,?_⟩
    intro tr
    rcases r.tracks_rim ⟨tr,h.rim_eq.symm ▸ (show x ∈ nodes (B ++ w.core ++ A) ∪
        nodes O from .inl all)⟩ with l | j
    · exact (List.nodup_append'.mp n).2.2 (List.mem_append_right _ m) l
    exact (List.nodup_append'.mp (List.nodup_append'.mp n).1).2.2 j m
  intro i
  rw [localArc,nodes_append]
  exact ⟨_,(r.path i).left,.inl (r.left i)⟩

end Sector

#print axioms Sector
#print axioms Sector.rim_eq
#print axioms Sector.near
#print axioms Sector.far
#print axioms Sector.safe
#print axioms Sector.fence
end GNRS.Ear
