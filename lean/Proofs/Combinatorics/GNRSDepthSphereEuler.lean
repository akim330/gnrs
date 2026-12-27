import Proofs.Combinatorics.GNRSDepthRings

/-!
# Connectivity and Euler identity after closing a disk

A point in the disk can reach a port using old edges. Every port
has its own spoke to the new pole. On closing, exactly the rim
length many new faces and three times as many darts are added.
This changes the Euler characteristic from one to two.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc
namespace Circle
variable {G : SimpleGraph V} {S : Set V} {L : List V} {F : Set (List V)}
  {x y : V} (P : Disc.Patch G S L F)


include P

theorem connected : (graph G S L).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inr 0,?_⟩
  rintro (x|i)
  · obtain ⟨t,ht,C,sub,c,hx,ct⟩ := P.access x x.property
    let f : G.induce C →g graph G S L :=
      ⟨fun y => .inl ⟨y,sub y.property⟩,fun e => contains e⟩
    have e : (graph G S L).Adj (.inr 0) (f ⟨t,ct⟩) := ⟨ht,rfl⟩
    exact e.reachable.trans ((c.preconnected ⟨t,ct⟩ ⟨x,hx⟩).map f)
  have eq : i = 0 := Subsingleton.elim _ _
  subst i
  exact .rfl

theorem characteristic [Finite V] :
    Nat.card (S ⊕ Fin 1) + Nat.card (capped L F) + 0 = (graph G S L).edgeSet.ncard + 2 := by
  have h := (closed P).count
  rw [dart_count P] at h
  rw [Nat.card_sum,Nat.card_fin,Nat.card_coe_set_eq,Nat.card_coe_set_eq,count P]
  have := P.euler
  omega

/-- In the fan, each successive pair has a common triangular face. -/
theorem corner [Finite V] (x y : S) (h : Next L x.val y.val) :
    ∃ f, (closed P).listing.tiles.side f (.inr 0) (.inl x) ∧
      (closed P).listing.tiles.side f (.inr 0) (.inl y) := by
  let f : capped L F := ⟨[pole,old y,old x],.inr (Fan.mem (h.map old))⟩
  exact ⟨f,.inr (Fan.last _ _ _),.inl (Fan.first _ _ _)⟩

#print axioms connected
#print axioms characteristic
#print axioms corner

end Circle
end GNRS.Depth
