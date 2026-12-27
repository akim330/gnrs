import Proofs.Combinatorics.GNRSEarPullback

/-!
# Protected intervals from a local disk

The smaller cross-free graph need only agree with the ambient graph
inside a prescribed region and on its first exiting edges. Every exit
is accompanied by a connection, outside the region, to the complementary
arc of the disk. A disjoint connection starting between the ends of an
internal route therefore cannot leave the region.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G H : SimpleGraph V} {S K Z A B : Set V}
    {W O Y : List V} {a b x y : V}

lemma cannot_exit (clear : Clear H K (W ++ Y)) (order : [a,x,b] <+ W)
    (p : Pair H K a x b y) (out : y ∈ Y) : False :=
  clear (order.append (List.singleton_sublist.mpr out)) p

lemma must_stay (nd : W.Nodup) (clear : Clear H K (W ++ Y)) (order : [a,x,b] <+ W)
    (p : Pair H K a x b y) (hy : y ∈ W ++ Y) : [a,y,b] <+ W := by
  have yw := (List.mem_append.mp hy).resolve_right (cannot_exit clear order p)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (order.subset (by simp : a ∈ [a,x,b]))
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (order.subset (by simp : x ∈ [_,x,b]))
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (order.subset (by simp : b ∈ [_,_,b]))
  obtain ⟨l,rfl⟩ := List.mem_iff_get.mp yw
  obtain ⟨ij,jk⟩ := (triple_indices nd).mp order
  have ne : i ≠ l ∧ k ≠ l := by
    obtain ⟨_,_,_,_,_,_,sep,ia,ka,_,lb⟩ := p
    exact ⟨fun e => Set.disjoint_left.mp sep (e ▸ ia) lb,
      fun e => Set.disjoint_left.mp sep (e ▸ ka) lb⟩
  rw [triple_indices nd]
  constructor
  · by_contra bad
    have s := (four_indices nd).mpr (show l < i ∧ i < j ∧ j < k by omega)
    exact clear (List.sublist_append_of_sublist_left s) p.rotate.rotate.rotate
  by_contra bad
  have s := (four_indices nd).mpr (show i < j ∧ j < k ∧ k < l by omega)
  exact clear (List.sublist_append_of_sublist_left s) p

/-- Local data sufficient for protection. The ambient rim is W ++ O
and the disk rim is W ++ Y. Exiting edges refer to the ambient graph. -/
structure Shelter (G : SimpleGraph V) (S Z : Set V) (W O : List V)
    (H : SimpleGraph V) (K : Set V) (Y : List V) : Prop where
  nd : (W ++ O).Nodup
  clear : Clear H K (W ++ Y)
  inside : Z ⊆ K
  start : nodes W ⊆ Z
  contacts : nodes O ∩ Z ⊆ nodes Y
  edge : ∀ u ∈ Z, ∀ v ∈ S, G.Adj u v → v ∈ K ∧ H.Adj u v ∧
    (v ∉ Z → ∃ y ∈ Y, Via H (K \ Z) v y)

namespace Shelter

lemma confine (s : Shelter G S Z W O H K Y)
    (sub : A ⊆ S) (conn : (G.induce A).Connected) (region : A ⊆ Z)
    (left : a ∈ A) (right : b ∈ A) (order : [a,x,b] <+ W)
    (bs : B ⊆ S) (bc : (G.induce B).Connected) (apart : Disjoint A B) (bx : x ∈ B) :
    B ⊆ Z ∧ ∀ y ∈ B, y ∈ W ++ O → [a,y,b] <+ W := by
  have ac : (H.induce A).Connected := conn.mono fun u v e =>
    (s.edge _ (region u.property) _ (sub v.property) e).2.1
  have pair (z) (path : Via H (K \ A) x z) : Pair H K a x b z := by
    obtain ⟨C,t,c,cx,cz⟩ := path
    exact ⟨A,C,region.trans s.inside,t.trans sdiff_subset,ac,c,
      Set.disjoint_right.mpr (fun _ u => (t u).2),left,right,cx,cz⟩
  have xz := s.start (order.subset (by simp : x ∈ [a,x,b]))
  have all (v) (hv : v ∈ B) : v ∈ Z ∧ Via H (K \ A) x v := by
    apply propagate bc bx ⟨xz,Via.refl H ⟨s.inside xz,Set.disjoint_right.mp apart bx⟩⟩ _ hv
    rintro u _ w bw e ⟨uz,path⟩
    obtain ⟨kw,hw,exit⟩ := s.edge _ uz _ (bs bw) e
    have reach := path.step ⟨kw,Set.disjoint_right.mp apart bw⟩ hw
    refine ⟨?_,reach⟩
    by_contra out
    obtain ⟨z,yz,last⟩ := exit out
    have final := last.mono (show K \ Z ⊆ K \ A from
      fun _ m => ⟨m.1,fun h => m.2 (region h)⟩)
    exact cannot_exit s.clear order (pair z (reach.trans final)) yz
  refine ⟨fun v h => (all v h).1,?_⟩
  intro y by' hy
  obtain ⟨zy,path⟩ := all _ by'
  exact must_stay (s.nd.sublist (List.sublist_append_left ..)) s.clear order (pair y path)
    (List.mem_append.mpr ((List.mem_append.mp hy).imp_right (fun v => s.contacts ⟨v,zy⟩)))

lemma first_three (nd : (W ++ O).Nodup) {i x j : Fin (W ++ O).length}
    (ix : i < x) (xj : x < j) (bound : j.val < W.length) :
    [(W ++ O).get i,(W ++ O).get x,(W ++ O).get j] <+ W := by
  have eq (z : Fin (W ++ O).length) (k : z.val < W.length) :
      (W ++ O).get z = W.get ⟨z.val,k⟩ := by
    simp [List.getElem_append_left k]
  rw [eq i (by omega),eq x (by omega),eq j bound]
  exact (triple_indices (nd.sublist (List.sublist_append_left ..))).mpr ⟨ix,xj⟩

theorem quiet (s : Shelter G S Z W O H K Y) :
    Quiet G S (W ++ O).get W.length Z := by
  intro A sa ca za i j bound ia ja B sb cb sep x ix xj xb
  obtain ⟨sub,ord⟩ := s.confine sa ca za ia ja (first_three s.nd ix xj bound) sb cb sep xb
  refine ⟨sub,?_⟩
  intro y yb
  exact (triple_indices s.nd).mp
    (List.sublist_append_of_sublist_left (ord _ yb (List.get_mem _ y)))

end Shelter

#print axioms cannot_exit
#print axioms must_stay
#print axioms Shelter
#print axioms Shelter.confine
#print axioms Shelter.first_three
#print axioms Shelter.quiet
end GNRS.Ear
