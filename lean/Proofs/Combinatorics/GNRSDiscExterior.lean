import Proofs.Combinatorics.GNRSDiscContact

/-!
# Reaching a rim terminal from one of the two links

Use maximal connected extensions avoiding the other link. With three
path ends the extension of the terminal branch cannot touch the other
interior (the tripod argument). With four path ends the two extensions
together are closed under exterior edges, so at least one reaches an
old terminal. No hypothesis on shortest connectors is needed.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S D A B T : Set V} {a c x y z t : V}
  {L P O : List V}

/-- Extend A to the component in D avoiding the forbidden branch B. -/
lemma grow (sa : A ⊆ D) (ca : (G.induce A).Connected) (sep : Disjoint A B) :
    ∃ U, A ⊆ U ∧ U ⊆ D ∧ Disjoint U B ∧ (G.induce U).Connected ∧
      ∀ u ∈ U, ∀ v ∈ D, G.Adj u v → v ∈ U ∨ v ∈ B := by
  obtain ⟨x, hx⟩ := inhabited ca
  have s : A ⊆ D \ B := fun _ h => ⟨sa h, Set.disjoint_left.mp sep h⟩
  refine ⟨part G (D \ B) x, fun _ h => Via.along ca s hx h,
    (part_sub G _ _).trans sdiff_subset, Set.disjoint_left.mpr (fun _ h => (part_sub G _ _ h).2),
    part_connected G (s hx), ?_⟩
  intro u hu v hv e
  by_cases vb : v ∈ B
  · exact .inr vb
  · exact .inl (part_closed hu ⟨hv,vb⟩ e)

/-- A nonempty closed part of the exterior meets the terminals. -/
lemma Access.meet (h : Access G D T) (s : A ⊆ D) (n : A.Nonempty)
    (closed : ∀ u ∈ A, ∀ v ∈ D, G.Adj u v → v ∈ A) :
    ∃ t ∈ A, t ∈ T := by
  obtain ⟨x,hx⟩ := n
  obtain ⟨t,ht,C,c,k,cx,ct⟩ := h x (s hx)
  exact ⟨t,propagate k cx hx (fun u _ v hv e hu => closed u hu v (c hv) e) ct,ht⟩

namespace Side

variable [Finite V] (h : Side G S L a c P O D)
include h

lemma no_three (order : [x,y,z] <+ P)
    (sa : A ⊆ D) (sb : B ⊆ D) (body : Body G x z A) (cb : (G.induce B).Connected)
    (sep : Disjoint A B) (yb : ∃ v ∈ B, G.Adj y v) (bt : t ∈ B) (ot : t ∈ O) :
    False := by
  obtain ⟨U,bu,su,ua,cu,closed⟩ := grow sb cb sep.symm
  have quiet : ¬ Touch G A U := by
    obtain ⟨w,hw,yw⟩ := yb
    exact h.no_contact order sa su body cu ua.symm ⟨w,bu hw,yw⟩ (bu bt) ot
  obtain ⟨W,aw,sw,wu,cw,exit⟩ := grow sa body.conn ua.symm
  have sealed : ∀ u ∈ W, ∀ v ∈ D, G.Adj u v → v ∈ W := by
    intro u hu v hv e
    rcases exit u hu v hv e with k | k
    · exact k
    have au := (closed v k u (sw hu) e.symm).resolve_left (Set.disjoint_left.mp wu hu)
    exact (quiet ⟨u,au,v,k,e⟩).elim
  obtain ⟨r,wr,ro⟩ := h.access.meet sw (inhabited cw) sealed
  have rt : r ≠ t := fun e => Set.disjoint_left.mp wu wr (e ▸ bu bt)
  obtain ⟨u,hu,xu⟩ := body.left
  obtain ⟨v,hv,zv⟩ := body.right
  have wb := wu.mono_right bu
  rcases pair_or (mem_nodes.mp ro) ot rt with o | o
  · have xy : [x,y] <+ P := (show [x,y] <+ [x,y,z] by simp).trans order
    exact h.no_two xy o sw sb cw cb wb wr bt ⟨u,aw hu,xu⟩ yb
  · have yz : [y,z] <+ P := List.sublist_of_cons_sublist order
    exact h.no_two yz o sb sw cb cw wb.symm bt wr yb ⟨v,aw hv,zv⟩

lemma no_four (order : [x,y,z,t] <+ P) (sa : A ⊆ D) (sb : B ⊆ D)
    (left : Body G x z A) (right : Body G y t B) (sep : Disjoint A B) : False := by
  obtain ⟨U,au,su,ub,cu,exit⟩ := grow sa left.conn sep
  obtain ⟨W,bw,sw,wa,cw,exit'⟩ := grow sb right.conn sep.symm
  have closed : ∀ u ∈ U ∪ W, ∀ v ∈ D, G.Adj u v → v ∈ U ∪ W := by
    rintro u (hu | hu) v hv e
    · exact (exit u hu v hv e).imp_right (fun k => bw k)
    · exact ((exit' u hu v hv e).imp_right (fun k => au k)).symm
  obtain ⟨r,hr,ro⟩ := h.access.meet (union_subset su sw) (inhabited cu).inl closed
  rcases hr with hu | hw
  · have yz : [y,z,t] <+ P := List.sublist_of_cons_sublist order
    obtain ⟨v,hv,zv⟩ := left.right
    exact h.no_three yz sb su right cu ub.symm ⟨v,au hv,zv⟩ hu ro
  · have xy : [x,y,z] <+ P := (show [x,y,z] <+ [x,y,z,t] by simp).trans order
    obtain ⟨v,hv,yv⟩ := right.left
    exact h.no_three xy sa sw left cw wa.symm ⟨v,bw hv,yv⟩ hw ro

end Side

#print axioms grow
#print axioms Access.meet
#print axioms Side.no_three
#print axioms Side.no_four
end GNRS.Disc
