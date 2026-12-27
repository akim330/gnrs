import Proofs.Combinatorics.GNRSChannelRingGuard
import Proofs.Combinatorics.GNRSChannelRingNest
import Proofs.Combinatorics.GNRSTilesRotation

/-!
# Identifying the two sides in every planar rotation of a tiled ring

Nesting of the wheel family gives the two opposite heights.
The first contact and the protected path through the last wheel
put the two prescribed rim circuits at those same heights.
-/

namespace GNRS.Tiles.Crossing
open SimpleGraph Set Disc List Flat Round

variable {V : Type*} {G H : SimpleGraph V} {S X Y Z : Set V} {q k i : ℕ}
  {C : Channel G k q} {L M : List V}

/-- No vertex used by the channel after the first row is on
either horizontal side. -/
theorem near (h : Crossing C S X Y) (pos : 0 < i) (iq : i ≤ q) :
    nodes (C.wheel i).rim ⊆ S \ (X ∪ Y) :=
  fun _ m => ⟨h.sub (.inl ⟨i,Nat.zero_le _,by omega,m⟩),
    Set.disjoint_left.mp (h.later _ pos iq) m⟩

theorem mid (h : Crossing C S X Y) (iq : i < q) (j : Fin k) :
    nodes (C.mid i j) ⊆ S \ (X ∪ Y) :=
  fun _ m => ⟨h.sub (.inr ⟨i,Nat.zero_le _,by omega,j,m⟩),
    Set.disjoint_left.mp (h.radial _ iq j) m⟩

variable [Fintype V]

theorem nest (h : Crossing C S X Y) (D : Column.Rotation G)
    (b : Casing H G Z S X) : Nest H Z S X D C :=
  C.nest_of_contact D b
    (fun _ pos rq _ m => ⟨(h.near pos rq m).1,fun t => (h.near pos rq m).2 (.inl t)⟩)
    (fun _ _ rq j _ m => ⟨(h.mid rq j m).1,fun t => (h.mid rq j m).2 (.inl t)⟩)
    h.first

theorem separates (h : Crossing C S X Y) (low : (G.induce X).Connected)
    (high : (G.induce Y).Connected) {D : Column.Rotation G}
    (I : Indexing D (C.wheel i).rim) (pos : 0 < i) (iq : i < q) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ Drum.AtSide I X σ ∧ Drum.AtSide I Y (-σ) ∧
      (∀ j < i, Drum.AtSide I (nodes (C.wheel j).rim) σ) ∧
      ∀ j, i < j → j ≤ q → Drum.AtSide I (nodes (C.wheel j).rim) (-σ) := by
  obtain ⟨σ,pm,before,after⟩ := C.nested I pos iq
  obtain ⟨d,e⟩ := Set.disjoint_union_right.mp (h.later _ pos iq.le)
  refine ⟨σ,pm,(before 0 pos).same low d.symm h.first,?_,before,after⟩
  obtain ⟨E,_,conn,first,last,off⟩ := h.bridge
  exact ((after _ iq le_rfl).same conn (off _ iq) first).same high e.symm last

theorem ring (h : Crossing C S (nodes L) (nodes M)) (R : Ring G S L M)
    {D : Column.Rotation G} (I : Indexing D (C.wheel i).rim) (pos : 0 < i) (iq : i < q) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ Drum.AtSide I (nodes L) σ ∧
      Drum.AtSide I (nodes M) (-σ) ∧
      (∀ j < i, Drum.AtSide I (nodes (C.wheel j).rim) σ) ∧
      ∀ j, i < j → j ≤ q → Drum.AtSide I (nodes (C.wheel j).rim) (-σ) :=
  h.separates R.circuit.connected R.swap.circuit.connected I pos iq

#print axioms near
#print axioms mid
#print axioms nest
#print axioms separates
#print axioms ring
end GNRS.Tiles.Crossing
