import Proofs.Combinatorics.GNRSRoundTrim

/-!
# The annulus between arbitrary nested circuit sides

Menger supplies two paths wherever the ambient support is
biconnected. Without a prescribed order on one of the rims we
can simply reverse that rim when needed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W U X Y : List V} {A B S T : Set V}

open Depth Depth.Strip List
namespace Sheet

variable {C : Sheet D S L} {H : Sheet D S O}

variable (C H)

lemma cuts (two : Tiles.Biconnected G S) (back : nodes O ⊆ C.face)
    (front : Disjoint (nodes L) H.face) :
    ∃ a b c d U W X Y P Q, C.Cuts H a b c d U W X Y P Q := by
  obtain ⟨A,B,d,s,t,e,f,g,h,i,j⟩ := C.pair_supports H two
  have sep : Disjoint (nodes L) (nodes O) := front.mono_right (fun _ u => H.rim u)
  obtain ⟨a,ha,c,hc,P,p,z⟩ := trim e g h sep
  obtain ⟨b,hb,d',hd,Q,q,w⟩ := trim f i j sep
  have ab : a ≠ b := fun k => Set.disjoint_left.mp d ha.1 (k.symm ▸ hb.1)
  have cd : c ≠ d' := fun k => Set.disjoint_left.mp d hc.1 (k.symm ▸ hd.1)
  obtain ⟨U,W,o⟩ := ends ha.2 hb.2 ab
  obtain ⟨X,Y,r⟩ := ends hc.2 hd.2 cd
  exact ⟨a,b,c,d',U,W,X,Y,P,Q,o,r,back,front,
    radial_of_line p ha.2 hc.2 (z.trans (Set.sdiff_subset_sdiff_left s)) back front,
    radial_of_line q hb.2 hd.2 (w.trans (Set.sdiff_subset_sdiff_left t)) back front,
    d.mono (z.trans Set.sdiff_subset) (w.trans Set.sdiff_subset)⟩

lemma aligned (two : Tiles.Biconnected G S) (back : nodes O ⊆ C.face)
    (front : Disjoint (nodes L) H.face) (same : H.sign = C.sign) :
    Tiles.Ring (C.strip H) (C.zone H) L O ∧ Tiles.Biconnected (C.strip H) (C.zone H) := by
  obtain ⟨a,b,c,d,U,W,X,Y,P,Q,r⟩ := C.cuts H two back front
  have ne : a ≠ c := fun e => Set.disjoint_left.mp r.sep r.top (e.symm ▸ r.bottom)
  obtain ⟨y,s⟩ := Step.out r.left.line.start r.left.line.last ne
  refine r.ring ?_ two
  exact fun _ _ m _ _ => C.annular_sum H r.sheet r.flip.sheet r.loop_eq
    rfl rfl same (C.inside r.top) (r.seam_step s) m _

def reverse : Sheet D S L.reverse where
  conn := C.conn
  circuit := ⟨List.nodup_reverse.mpr C.circuit.nd,by simpa using C.circuit.long,
    fun _ _ e => (C.circuit.edge (by simpa using e.reverse)).symm⟩
  inside := by rw [nodes_reverse]; exact C.inside
  idx := {
    turn := fun x y => -C.idx.turn x y
    height := fun x => -C.idx.height x
    level := by intro x h; rw [C.idx.level (List.mem_reverse.mp h),neg_zero]
    plain := by intro x h y; rw [C.idx.plain (fun z => h (List.mem_reverse.mpr z)),neg_zero]
    sign := by
      intro x a b u v y
      rw [C.idx.sign (show Next L b x by simpa using v.reverse)
        (show Next L x a by simpa using u.reverse)]
      unfold side
      rw [Spin.sign_swap (D.rank x b) (D.rank x a)]
      ring
    across := by
      intro a b e
      have := C.idx.across e
      omega
  }
  sign := -C.sign
  unit := by have := C.unit; omega

lemma reverse_face : C.reverse.face = C.face := by
  ext
  simp [face,reverse]

lemma reverse_graph : C.reverse.graph = C.graph := by
  ext x y
  have m : Border L.reverse x y ↔ Border L x y := by
    have u : Surface.Same L.reverse L := .inr (by rw [List.reverse_reverse])
    exact ⟨u.side,u.symm.side⟩
  simp only [graph,Indexing.bank,reverse,Indexing.color,m]
  constructor <;> rintro ⟨e,h|h⟩ <;> try exact ⟨e,.inl h⟩
  · exact ⟨e,.inr (by omega)⟩
  exact ⟨e,.inr (by omega)⟩

lemma reverse_strip (sep : Disjoint (nodes L) (nodes O)) :
    C.strip H.reverse = C.strip H := by
  ext x y
  have t : Disjoint (nodes L) (nodes O.reverse) := by rwa [nodes_reverse]
  have m : Border O.reverse x y ↔ Border O x y := by
    have u : Surface.Same O.reverse O := .inr (by rw [List.reverse_reverse])
    exact ⟨u.side,u.symm.side⟩
  rw [C.strip_iff H.reverse t,C.strip_iff H sep,H.reverse.tile,H.tile,
    m,H.reverse_graph,H.reverse_face]

theorem ring (two : Tiles.Biconnected G S) (back : nodes O ⊆ C.face)
    (front : Disjoint (nodes L) H.face) :
    Tiles.Ring (C.strip H) (C.zone H) L O ∧ Tiles.Biconnected (C.strip H) (C.zone H) := by
  by_cases eq : H.sign = C.sign
  · exact C.aligned H two back front eq
  have sep : Disjoint (nodes L) (nodes O) := front.mono_right (fun _ m => H.rim m)
  have sign : H.reverse.sign = C.sign := by
    change -H.sign = C.sign
    have := C.unit
    have := H.unit
    omega
  have r := C.aligned H.reverse two (by rwa [nodes_reverse]) (by rwa [H.reverse_face]) sign
  have z : C.zone H.reverse = C.zone H := by rw [zone,zone,H.reverse_face,nodes_reverse]
  rw [C.reverse_strip H sep,z] at r
  exact ⟨r.1.reorder (.refl _) (.inr (by rw [List.reverse_reverse])),r.2⟩

lemma contained (back : nodes O ⊆ C.face) (front : Disjoint (nodes L) H.face) :
    H.face ⊆ C.face \ nodes L := by
  intro x u
  obtain ⟨y,m,A,s,c,i,j⟩ := H.access x u
  have sub : A ⊆ S \ nodes L :=
    fun _ h => ⟨(s h).1,fun z => Set.disjoint_left.mp front z (s h)⟩
  have cg : (G.induce A).Connected := by
    apply c.mono
    intro u v e
    exact (show H.graph.Adj u.val v.val from e).1
  exact ⟨C.remain sub cg j i (back m),(sub i).2⟩

lemma sub_arrows (back : nodes O ⊆ C.face) (front : Disjoint (nodes L) H.face) :
    H.arrows ⊆ C.arrows := by
  rintro ⟨x,y⟩ e
  have m := C.contained H back front e.1
  obtain ⟨u,v,w,_⟩ := H.arrow_iff.mp e
  exact C.arrow_iff.mpr ⟨u,v,w,(C.step_off m.1 m.2 u).1⟩

#print axioms cuts
#print axioms aligned
#print axioms reverse
#print axioms reverse_face
#print axioms reverse_graph
#print axioms reverse_strip
#print axioms ring
#print axioms contained
#print axioms sub_arrows

end Sheet
end GNRS.Round
