import Proofs.Combinatorics.GNRSRoundGlue
import Proofs.Combinatorics.GNRSTilesBiconnected

/-!
# Finding an interior path in any nonempty side of a circuit

Choose any component off the circuit on the requested side.
Deletion of one of its attachments leaves a path to a second
attachment. Connecting their neighbors through the component
gives a legal seam, even if the attachments are consecutive.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W U : List V} {A B S T : Set V}

open Depth Depth.Strip List
namespace Sheet
variable {C : Sheet D S L}

omit [Fintype V] in
lemma ends (m : a ∈ L) (r : b ∈ L) (ne : a ≠ b) :
    ∃ U W, L ~r two a U b W := by
  obtain ⟨P,Q,e⟩ := List.append_of_mem m
  subst L
  have q := List.isRotated_append (l := P) (l' := a :: Q)
  have z : b ∈ Q ++ P :=
    (mem_cons.mp (show b ∈ a :: (Q ++ P) from q.perm.mem_iff.mp r)).resolve_left ne.symm
  obtain ⟨U,W,u⟩ := List.append_of_mem z
  exact ⟨U,W,by simpa only [cons_append,u,two] using q⟩

include C in
/-- An interior component has at least two contacts. The
avoided vertex is allowed to be any prescribed rim vertex. -/
lemma contact (two : Tiles.Biconnected G S) (m : x ∈ S \ nodes L) (avoid : a ∈ L) :
    ∃ b ∈ L, b ≠ a ∧ ∃ u ∈ part G (S \ nodes L) x, G.Adj b u := by
  obtain ⟨_,c,_,n⟩ := C.circuit.adjacent avoid
  have xne : x ≠ a := by rintro rfl; exact m.2 avoid
  obtain ⟨A,s,conn,i,j⟩ := two.2 a x m.1 xne c (C.inside n.right) (n.ne C.circuit.nd).symm
  by_contra bad
  have all : c ∈ part G (S \ nodes L) x := by
    apply propagate (P := fun v => v ∈ part G (S \ nodes L) x) conn i (mem_part G m) _ j
    intro u _ v hv e k
    apply part_closed k _ e
    exact ⟨(s hv).1,fun h => bad ⟨v,h,(s hv).2,u,k,e.symm⟩⟩
  exact (part_sub _ _ _ all).2 n.right

lemma component (C : Sheet D S L) (m : x ∈ C.face \ nodes L) :
    part G (S \ nodes L) x ⊆ C.face \ nodes L := by
  rintro y ⟨A,sub,c,hx,hy⟩
  refine ⟨?_,(sub hy).2⟩
  apply propagate (P := fun z => z ∈ C.face) c hx m.1 _ hy
  intro u hu v hv e h
  exact C.interior (sub hv).1 (C.off_edge h (sub hu).2 e).symm

lemma path_line (C : Sheet D S L)
    (p : Line G u v P) (sub : nodes P ⊆ C.face \ nodes L)
    (ma : a ∈ L) (mb : b ∈ L) (ne : a ≠ b) (e : G.Adj a u) (f : G.Adj b v) :
    Line C.graph a b (Depth.segment a P b) := by
  have l : P.IsChain C.graph.Adj :=
    p.chain.imp_of_mem_imp fun x y h _ g => C.off_edge (sub h).1 (sub h).2 g
  have eu := (C.off_edge (sub p.start).1 (sub p.start).2 e.symm).symm
  have ev := C.off_edge (sub p.finish).1 (sub p.finish).2 f.symm
  refine ⟨⟨_,rfl⟩,⟨a :: P,rfl⟩,?_,?_⟩
  · have right : (P ++ [b]).IsChain C.graph.Adj := by
      apply l.append (List.isChain_singleton _)
      intro i h j r
      obtain ⟨T,g⟩ := p.last
      have eq : v = i := by simpa [g] using h
      have jb : b = j := by simpa using r
      exact eq ▸ jb ▸ ev
    obtain ⟨T,g⟩ := p.first
    rw [g,cons_append] at right
    rw [Depth.segment,g,cons_append]
    exact List.isChain_cons_cons.mpr ⟨eu,right⟩
  have a0 : a ∉ P := fun m => (sub m).2 ma
  have b0 : b ∉ P := fun m => (sub m).2 mb
  rw [Depth.segment,nodup_cons,nodup_append']
  exact ⟨by simp [a0,ne],p.nd,by simp,by simpa using b0⟩

#print axioms ends
#print axioms contact
#print axioms component
#print axioms path_line

end Sheet
end GNRS.Round
