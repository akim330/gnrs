import Proofs.Combinatorics.GNRSRoundIndex

/-!
# The side of an edge relative to a simple circuit

Read the label at either endpoint. Off the circuit the label is
constant on connected sets. At a circuit vertex it is zero on the
two boundary edges and is either 1 or -1 on all other edges.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Spin Set

variable {V : Type*} [Fintype V] {G H : SimpleGraph V}
  {x y z a b c d u v : V} {L M P Q : List V} {A B S T : Set V}

variable {D : Rotation G}

namespace Indexing

variable (I : Indexing D L) {σ : ℤ}

/-- Reading an edge from the two endpoints gives the same result. -/
def color (x y : V) := I.height x + I.turn x y

lemma symm (e : G.Adj x y) : I.color x y = I.color y x := I.across e

lemma away (hx : x ∉ L) (y : V) : I.color x y = I.height x := by
  rw [color,I.plain hx,add_zero]

lemma at_vertex (p : Next L a x) (s : Next L x b) (y : V) :
    I.color x y = side (D.rank x a) (D.rank x b) (D.rank x y) := by
  rw [color,I.level p.right,I.sign p s,zero_add]

lemma along (h : (G.induce A).Connected) (sub : Disjoint A (nodes L))
    (hx : x ∈ A) (hy : y ∈ A) : I.height y = I.height x := by
  have n := Set.disjoint_left.mp sub
  apply Disc.propagate (P := fun z => I.height z = I.height x) h hx rfl _ hy
  intro u hu v hv e k
  rw [← k,← I.away (n hv) u,← I.away (n hu) v,I.symm e]

lemma contact (e : G.Adj x y) (out : y ∉ L) : I.height y = I.color x y :=
  (I.away out x).symm.trans (I.symm e.symm)

lemma border (C : Circuit G L) (h : Depth.Border L x y) : I.color x y = 0 := by
  obtain ⟨p,s,l,r⟩ := C.adjacent h.left
  rw [I.at_vertex l r]
  rcases h with n|n
  · rw [n.succ r C.nd,same_right]
  rw [n.pred l C.nd,same_left]

lemma regular (C : Circuit G L) (hx : x ∈ L) (e : G.Adj x y) (nb : ¬Depth.Border L x y) :
    I.color x y = 1 ∨ I.color x y = -1 := by
  obtain ⟨p,s,l,r⟩ := C.adjacent hx
  rw [I.at_vertex l r]
  exact C.change D l r e (fun eq => nb (.inr (eq.symm ▸ l))) (fun eq => nb (.inl (eq.symm ▸ r)))

/-- Keep the named side and the edges of the circuit. -/
def bank (σ : ℤ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (Depth.Border L x y ∨ I.color x y = σ)
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.imp Depth.Border.symm ((I.symm e.1) ▸ ·)⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

lemma bound : I.bank σ ≤ G := fun _ _ e => e.1

lemma named (e : (I.bank σ).Adj x y) (l : Next L a x) (r : Next L x b)
    (ne : y ≠ a) (nu : y ≠ b) (C : Circuit G L) :
    side (D.rank x a) (D.rank x b) (D.rank x y) = σ := by
  rw [← I.at_vertex l r]
  exact e.2.resolve_left (fun m => m.elim (fun h => nu (h.succ r C.nd))
    (fun h => ne (h.pred l C.nd)))

/-- If a connected set away from the circuit contains one endpoint,
the edge's color determines the height throughout the set. -/
lemma sweep (h : (G.induce A).Connected) (sub : Disjoint A (nodes L))
    (e : G.Adj x y) (hy : y ∈ A) (hz : z ∈ A) : I.height z = I.color x y :=
  (I.along h sub hy hz).trans (I.contact e (Set.disjoint_left.mp sub hy))


#print axioms color
#print axioms symm
#print axioms away
#print axioms at_vertex
#print axioms along
#print axioms contact
#print axioms border
#print axioms regular
#print axioms bank
#print axioms bound
#print axioms named
#print axioms sweep

end Indexing
end GNRS.Round
