import Proofs.Combinatorics.GNRSDiscDivide
import Proofs.Combinatorics.GNRSDiscAugment

/-!
# Lifting crosses with at most two new ends

On one side of a splitting chord P, write D for the vertices outside
the chord, O for the open old arc, and L for the original rim. Any
two ends on the chord can be extended along disjoint pieces of it.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S D A B : Set V} {a c x y z t : V}
  {L P O : List V}

/-- Data for either side, oriented from a to c along the chord. -/
structure Side (G : SimpleGraph V) (S : Set V) (L : List V) (a c : V)
    (P O : List V) (D : Set V) : Prop where
  distinct : L.Nodup
  clear : Clear G S L
  robust : Robust G S (nodes L)
  chord : Chord G a c P
  order : a :: c :: O <+ L
  path : nodes P ⊆ S
  outside : D ⊆ S \ nodes P
  arc : nodes O ⊆ D
  access : Access G D (nodes O)

namespace Side

variable (h : Side G S L a c P O D)
include h

lemma off : Disjoint (nodes P) D :=
  Set.disjoint_left.mpr fun _ hp hd => (h.outside hd).2 hp

lemma nd : (P ++ O).Nodup :=
  List.nodup_append'.mpr ⟨h.chord.nd, (h.distinct.sublist h.order).of_cons.of_cons,
    fun _ hp ho => Set.disjoint_left.mp h.off hp (h.arc ho)⟩

lemma sub : nodes P ∪ D ⊆ S := union_subset h.path (h.outside.trans sdiff_subset)

omit h in
lemma interior (s : A ⊆ nodes P ∪ D) : A \ nodes P ⊆ D :=
  fun _ q => (s q.1).resolve_left q.2

lemma no_zero (o : [x,y,z,t] <+ O)
    (p : Cross G (nodes P ∪ D) (nodes (P ++ O)) x y z t A B) : False := by
  apply h.clear ((o.cons c).cons a |>.trans h.order)
  exact ⟨A,B,p.left.trans h.sub,p.right.trans h.sub,p.ca,p.cb,p.apart,
    p.first,p.third,p.second,p.fourth⟩

lemma no_one (hx : x ∈ P) (o : [y,z,t] <+ O)
    (p : Cross G (nodes P ∪ D) (nodes (P ++ O)) x y z t A B) : False := by
  have inside : nodes P ⊆ nodes (P ++ O) := by rw [nodes_append]; exact subset_union_left
  have ny : y ∉ nodes P := (h.outside (h.arc (o.subset (by simp)))).2
  have nt : t ∉ nodes P := (h.outside (h.arc (o.subset (by simp)))).2
  obtain ⟨B', b, cb, by', bt⟩ :=
    (p.bd.mono (sdiff_subset_sdiff_right inside)).via ⟨p.second,ny⟩ ⟨p.fourth,nt⟩
  have ca : (G.induce (nodes P ∪ A)).Connected :=
    induce_union_connected h.chord.conn.preconnected p.ca.preconnected ⟨x,hx,p.first⟩
  apply h.clear (((o.cons c).cons_cons a).trans h.order)
  refine ⟨_, B', union_subset h.path (p.left.trans h.sub),
    b.trans (sdiff_subset.trans (p.right.trans h.sub)), ca, cb, ?_,
    .inl h.chord.start, .inr p.third, by', bt⟩
  exact Set.disjoint_union_left.mpr
    ⟨Set.disjoint_left.mpr fun _ k w => (b w).2 k,
      p.apart.mono_right (b.trans sdiff_subset)⟩

/-- Two disjoint terminal branches reaching the path in the indicated
order would give a cross on the old rim. -/
lemma no_two (o : [x,y] <+ P) (arc : [z,t] <+ O) (sa : A ⊆ D) (sb : B ⊆ D)
    (ca : (G.induce A).Connected) (cb : (G.induce B).Connected) (sep : Disjoint A B)
    (za : z ∈ A) (tb : t ∈ B) (xa : ∃ u ∈ A, G.Adj x u) (yb : ∃ v ∈ B, G.Adj y v) :
    False := by
  obtain ⟨U,W,p⟩ := h.chord.toLine.pair o
  obtain ⟨u,hu,e⟩ := xa
  obtain ⟨v,hv,f⟩ := yb
  apply h.clear (((arc.cons_cons c).cons_cons a).trans h.order)
  refine ⟨U ∪ A,W ∪ B,union_subset (p.left.trans h.path)
      (sa.trans (h.outside.trans sdiff_subset)),
    union_subset (p.right.trans h.path) (sb.trans (h.outside.trans sdiff_subset)),
    connected_induce_union p.ca.preconnected ca.preconnected p.lx hu e,
    connected_induce_union p.cb.preconnected cb.preconnected p.rz hv f,
    ?_,.inl p.la,.inr za,.inl p.rc,.inr tb⟩
  exact Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_right.mpr ⟨p.apart,h.off.mono p.left sb⟩,
      Set.disjoint_union_right.mpr ⟨h.off.symm.mono sa p.right,sep⟩⟩

end Side

#print axioms Side.off
#print axioms Side.nd
#print axioms Side.sub
#print axioms Side.interior
#print axioms Side.no_zero
#print axioms Side.no_one
#print axioms Side.no_two
end GNRS.Disc
