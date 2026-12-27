import Proofs.Combinatorics.GNRSRoundAttachment

/-!
# A polygonal disk for either side of any simple circuit

Only biconnectivity on the ambient support is needed. Every
interior component or additional chord provides a cut. Induction
on directed edges deals also with paths whose endpoints are
already consecutive on the rim.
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

variable (C : Sheet D S L)

lemma split_inside (two : Tiles.Biconnected G S) (m : x ∈ C.face \ nodes L) :
    ∃ a b U W P, C.Seam a b U W P := by
  have i : x ∈ S \ nodes L := ⟨m.1.1,m.2⟩
  obtain ⟨c,hc⟩ := Disc.inhabited C.circuit.connected
  obtain ⟨a,ha,_,u,h,e⟩ := contact (C := C) two i hc
  obtain ⟨b,hb,ne,v,k,f⟩ := contact (C := C) two i ha
  obtain ⟨U,W,o⟩ := ends ha hb ne.symm
  have via := Via.along (part_connected G i) (C.component m) h k
  obtain ⟨P,p,s⟩ := via.line
  exact ⟨a,b,U,W,P,o,C.path_line p s ha hb ne.symm e f,s,fun z =>
    False.elim ((List.ne_nil_of_mem p.start) z)⟩

lemma split_chord (ma : a ∈ L) (mb : b ∈ L) (e : C.graph.Adj a b)
    (off : ¬ Border L a b) : ∃ a b U W P, C.Seam a b U W P := by
  obtain ⟨U,W,o⟩ := ends ma mb e.ne
  refine ⟨a,b,U,W,[],o,⟨⟨_,rfl⟩,⟨[a],rfl⟩,?_,?_⟩,by simp,fun _ => off⟩
  · exact List.isChain_cons_cons.mpr ⟨e,List.isChain_singleton _⟩
  simp [Depth.segment,e.ne]

lemma cases_of_connected (two : Tiles.Biconnected G S) :
    Polygon C.graph C.face L ∨ ∃ a b U W P, C.Seam a b U W P := by
  by_cases h : ∃ a b U W P, C.Seam a b U W P
  · exact .inr h
  have sub : C.face ⊆ nodes L :=
    fun x m => by_contra fun no => h (C.split_inside two ⟨m,no⟩)
  exact .inl ⟨Set.Subset.antisymm sub (fun _ m => C.rim m),
    fun _ u _ v e => by_contra fun no => h (C.split_chord (sub u) (sub v) e no)⟩

/-- The result gives all of the chosen side, without a
preliminary deletion of components with few attachments. -/
theorem patch (two : Tiles.Biconnected G S) : ∃ F, Patch C.graph C.face L F := by
  induction hn : C.arrows.ncard using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    rcases C.cases_of_connected two with p|⟨a,b,U,W,P,h⟩
    · exact ⟨_,p.patch C.circuit.nd C.circuit.long⟩
    obtain ⟨F,f⟩ := ih _ (h.divides.smaller.1.trans_eq hn) h.left rfl
    obtain ⟨J,j⟩ := ih _ (h.divides.smaller.2.trans_eq hn) h.right rfl
    exact ⟨F ∪ J,h.glue f j⟩

#print axioms split_inside
#print axioms split_chord
#print axioms cases_of_connected
#print axioms patch

end Sheet
end GNRS.Round
