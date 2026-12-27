import Proofs.Combinatorics.GNRSCylinderContact

/-!
# The side of a row contact

A connected set away from the circuit lies at a single height.
All its edges lie on that side. This remains true after putting
back a chosen incident vertex of the circuit. In particular the
side of a contact is exactly the side of the adjacent row.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set List

variable {V : Type*} {n p d : ℕ} {G H : SimpleGraph V} {D K S C A B T : Set V}
  {f : Fin p → V} {x y z a b c : V} {i j k : Fin n} {r s : ℕ}

namespace Drum

variable {M : Drum H K f n d} {W U : Wheel H n} {t : ℕ}
open Round
variable [Fintype V] {D₀ : Column.Rotation H} {I : Indexing D₀ W.rim}
  {σ τ : ℤ}

/-- Every vertex of the given set lies away from the circuit,
at the specified height. -/
def AtSide {L : List V} (I : Indexing D₀ L) (A : Set V) (σ : ℤ) :=
  ∀ x ∈ A, x ∉ L ∧ I.height x = σ

namespace AtSide
variable {L : List V} {J : Indexing D₀ L} (a₀ : AtSide J A σ)

lemma exists_side (J : Indexing D₀ L) (conn : (H.induce A).Connected)
    (dis : Disjoint A (nodes L)) : ∃ σ, AtSide J A σ := by
  obtain ⟨x,hx⟩ := Disc.inhabited conn
  exact ⟨J.height x,fun _ h => ⟨Set.disjoint_left.mp dis h,J.along conn dis hx h⟩⟩

include a₀

lemma same (conn : (H.induce B).Connected) (dis : Disjoint B (nodes L))
    (meet : (B ∩ A).Nonempty) : AtSide J B σ := by
  obtain ⟨x,m,b⟩ := meet
  exact fun _ h => ⟨Set.disjoint_left.mp dis h,(J.along conn dis m h).trans (a₀ x b).2⟩

lemma smaller (sub : B ⊆ A) : AtSide J B σ := fun _ m => a₀ _ (sub m)

lemma edge (hx : x ∈ A) (e : H.Adj x y) : (J.bank σ).Adj x y :=
  ⟨e,.inr ((J.away (a₀ _ hx).1 y).trans (a₀ _ hx).2)⟩

lemma connected (conn : (H.induce A).Connected) : ((J.bank σ).induce A).Connected :=
  conn.mono (fun u _ e => a₀.edge u.property e)

lemma sign (circ : Circuit H L) (m : x ∈ A) (e : H.Adj y x) (hy : y ∈ L) :
    σ = 1 ∨ σ = -1 := by
  obtain ⟨off,h⟩ := a₀ _ m
  have b := J.regular circ hy e (fun a => off (Depth.Border.right a))
  rwa [← J.contact e off,h] at b

end AtSide

namespace Contact

variable (h : M.Contact W r s j x A) (side : AtSide I (M.level s) σ)

include h side

lemma transfer : AtSide I A σ := by
  obtain ⟨u,hu,m⟩ := h.far
  exact side.same h.conn h.off ⟨u,hu,_,m⟩

lemma sign : σ = 1 ∨ σ = -1 := by
  obtain ⟨u,m,e⟩ := h.near
  exact (h.transfer side).sign W.circuit m e (W.sub _ h.endpt)

lemma hook : ∃ v ∈ M.level s, Via (I.bank σ) (insert x A) x v := by
  obtain ⟨v,hv,n⟩ := h.far
  obtain ⟨u,hu,e⟩ := h.near
  have ok := h.transfer side
  exact ⟨v,⟨_,n⟩,_,Subset.rfl,insert_connected (ok.connected h.conn) hu
    (ok.edge hu e.symm).symm,.inl rfl,.inr hv⟩


#print axioms transfer
#print axioms sign
#print axioms hook

end Contact
#print axioms AtSide
#print axioms AtSide.exists_side
#print axioms AtSide.same
#print axioms AtSide.edge
#print axioms AtSide.smaller
#print axioms AtSide.connected
#print axioms AtSide.sign
end Drum
end GNRS.Flat
