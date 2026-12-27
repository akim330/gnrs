import Proofs.Combinatorics.GNRSRoundAnnulus
import Proofs.Combinatorics.GNRSGridMenger

/-!
# Two disjoint paths between arbitrary rings

Apply finite vertex Menger on the support, then shorten both
witnesses to remove all other contacts with the two circuits.
The endpoints remain distinct on each circuit.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W : List V} {A B S T : Set V}

namespace Sheet
variable (C : Sheet D S L) (H : Sheet D S O) (E : Sheet D S M) (F : Sheet D S N)

include C in
lemma spare (u : V) : ∃ x ∈ L, x ≠ u := by
  obtain ⟨x,m⟩ := Disc.inhabited C.circuit.connected
  by_cases h : x = u
  · obtain ⟨a,_,p,_⟩ := C.circuit.adjacent m
    exact ⟨a,p.left,(p.ne C.circuit.nd).trans_eq h⟩
  exact ⟨x,m,h⟩

include C H in
lemma pair_linkage (two : Tiles.Biconnected G S) :
    Grid.Linkage (Steiner.internal G S) (nodes L) (nodes O) 2 := by
  apply Grid.menger
  intro A B z left right
  by_contra low
  obtain ⟨u,cut⟩ : ∃ u : V, A ∩ B ⊆ {u} := by
    rcases (Set.ncard_le_one_iff_eq (s := A ∩ B)).mp (by omega) with h|⟨v,h⟩
    · obtain ⟨u,_⟩ := Disc.inhabited C.circuit.connected
      exact ⟨u,by simp [h]⟩
    exact ⟨v,h.subset⟩
  obtain ⟨x,hx,xu⟩ := C.spare u
  obtain ⟨y,hy,yu⟩ := H.spare u
  obtain ⟨T,sub,c,m,n⟩ := two.2 u x (C.inside hx) xu y (H.inside hy) yu
  have inA : y ∈ A := by
    apply propagate (P := fun x => x ∈ A) c m (left hx) _ n
    intro i hi j hj e old
    by_contra off
    have ib : i ∉ B := fun b => (sub hi).2 (cut ⟨old,b⟩)
    have jb : j ∈ B := Or.resolve_left
      (show j ∈ A ∪ B from z.cover.symm ▸ Set.mem_univ j) off
    exact z.apart i ⟨old,ib⟩ j ⟨jb,off⟩ ⟨e,(sub hi).1,(sub hj).1⟩
  exact yu (cut ⟨inA,right hy⟩)

include C H in
lemma pair_supports (two : Tiles.Biconnected G S) :
    ∃ A B : Set V, Disjoint A B ∧ A ⊆ S ∧ B ⊆ S ∧ (G.induce A).Connected ∧
      (G.induce B).Connected ∧ (A ∩ nodes L).Nonempty ∧ (A ∩ nodes O).Nonempty ∧
      (B ∩ nodes L).Nonempty ∧ (B ∩ nodes O).Nonempty := by
  obtain ⟨f,g,p,h,dis⟩ := C.pair_linkage H two
  let X (i : Fin 2) := nodes (p i).support
  have source (i : Fin 2) : f i ∈ X i := (p i).start_mem_support
  have target (i : Fin 2) : g i ∈ X i := (p i).end_mem_support
  have conn (i) : ((Steiner.internal G S).induce (X i)).Connected :=
    chain_connected (p i).isChain_adj_support (List.ne_nil_of_mem (source i))
  have sub (i) : X i ⊆ S := fun _ m => propagate (P := fun x => x ∈ S)
    (conn i) (source i) (C.inside (h i).1) (fun _ _ _ _ e _ => e.2.2) m
  have real (i) : (G.induce (X i)).Connected := by
    apply (conn i).mono
    intro x y e
    exact (show (Steiner.internal G S).Adj x.val y.val from e).1
  exact ⟨X 0,X 1,Set.disjoint_left.mpr (fun z => dis 0 1 (by decide) z),
    sub _,sub _,real _,real _,⟨_,source _,(h _).1⟩,⟨_,target _,(h _).2.1⟩,
    ⟨_,source _,(h _).1⟩,⟨_,target _,(h _).2.1⟩⟩

#print axioms spare
#print axioms pair_linkage
#print axioms pair_supports

end Sheet
end GNRS.Round
