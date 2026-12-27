import Proofs.Combinatorics.GNRSDiscLinks

/-!
# Choosing both links of a cross

Two disjoint connected sets in alternating order can be used as
disjoint reserves of vertices. The links selected in those reserves
have no intermediate rim points. Depending on where the linear order
was cut, we may need to start the selection from the reverse order.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S R A B P : Set V} {a b c d x y z : V}
  {L : List V}

/-- A cross together with disjoint reserves for the two links. -/
structure Cross (G : SimpleGraph V) (S R : Set V) (a b c d : V) (A B : Set V) : Prop where
  left : A ⊆ S
  right : B ⊆ S
  ca : (G.induce A).Connected
  cb : (G.induce B).Connected
  apart : Disjoint A B
  first : a ∈ A
  third : c ∈ A
  second : b ∈ B
  fourth : d ∈ B
  ac : Link G (A \ R) a c
  bd : Link G (B \ R) b d

lemma Cross.pair (p : Cross G S R a b c d A B) : Pair G S a b c d :=
  ⟨A,B,p.left,p.right,p.ca,p.cb,p.apart,p.first,p.third,p.second,p.fourth⟩

lemma Pair.trim (p : Pair G S a b c d) (order : [a,b,c,d] <+ L) (nd : L.Nodup) :
    ∃ x y z t A B, [x,y,z,t] <+ L ∧ Cross G S (nodes L) x y z t A B := by
  obtain ⟨A,B,s,t,l,r,h,aa,ac,bb,bd⟩ := p
  have off := Set.disjoint_left.mp h
  obtain ⟨x,ax,z,az,w,o|o⟩ := choose_link order nd l aa ac (fun a => off a bb)
    (fun a => off a bd)
  · have rev : [d,z,b,x] <+ L.reverse := by simpa using o.reverse
    obtain ⟨u,bu,v,bv,q,ord⟩ := choose_link rev (List.nodup_reverse.mpr nd) r bd bb
      (off az) (off ax)
    rw [nodes_reverse] at q
    rcases ord with e | e
    · exact ⟨x,v,z,u,A,B,by simpa using e.reverse,
        s,t,l,r,h,ax,az,bv,bu,w,q.symm⟩
    · exact ⟨u,x,v,z,B,A,by simpa using e.reverse,
        t,s,r,l,h.symm,bu,bv,ax,az,q,w⟩
  · obtain ⟨u,bu,v,bv,q,ord|ord⟩ := choose_link o nd r bb bd (off az) (off ax)
    · exact ⟨u,z,v,x,B,A,ord,t,s,r,l,h.symm,bu,bv,az,ax,q,w.symm⟩
    · exact ⟨z,v,x,u,A,B,ord,s,t,l,r,h,az,ax,bv,bu,w.symm,q.symm⟩

/-- In an arc-to-path link, retain the old rim terminal z and the
interior, stopping just before the new path terminal x. -/
lemma Link.leg (p : Link G (A \ R) x z) (sub : P ⊆ R) (az : z ∈ A) (off : z ∉ P) :
    ∃ D ⊆ A \ P, (G.induce D).Connected ∧ z ∈ D ∧ ∃ v ∈ D, G.Adj x v := by
  rcases p with e | ⟨C,s,w⟩
  · exact ⟨{z}, singleton_subset_iff.mpr ⟨az,off⟩,point G z,rfl,z,rfl,e⟩
  obtain ⟨u,hu,xu⟩ := w.left
  obtain ⟨v,hv,zv⟩ := w.right
  exact ⟨insert z C, insert_subset ⟨az,off⟩ (s.trans (sdiff_subset_sdiff_right sub)),
    insert_connected w.conn hv zv, .inl rfl, u, .inr hu, xu⟩

lemma Link.opened (p : Link G (A \ R) x z) (sub : P ⊆ R) (far : ¬ G.Adj x z) :
    ∃ D ⊆ A \ P, Body G x z D := by
  obtain ⟨C,s,w⟩ := p.resolve_left far
  exact ⟨C,s.trans (sdiff_subset_sdiff_right sub),w⟩

#print axioms Cross.pair
#print axioms Pair.trim
#print axioms Link.leg
#print axioms Link.opened
end GNRS.Disc
