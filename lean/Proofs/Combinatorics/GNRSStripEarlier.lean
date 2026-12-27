import Proofs.Combinatorics.GNRSStripApex

/-!
# Restoring a vertex charged to the first strip

When the second separator is empty, the path across the two
gaps already gives the restoration witness. Its two endpoints
lie on the near rims of the two collars. No other vertex enters
either collar, so every vertex lies in both gate societies.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set

variable {V : Type*} {G H E : SimpleGraph V} {A B K J S T X Y Z D L R : Set V}
    {x y z : V} {P : List V}


/-- A gap-to-gap path. Only the steps next to the restored
vertex are allowed to use edges outside the host. -/
structure Earlier (E G : SimpleGraph V) (z : V) (Z K J R S : Set V)
    (x y : V) (P : List V) : Prop where
  first : x ∈ R
  last : y ∈ S
  path : Line G x y P
  paid : nodes P ∩ Z = {z}
  interior : Disjoint (nodes P \ {x,y}) (K ∪ J)
  real : P.IsChain (fun u v => u = z ∨ v = z ∨ E.Adj u v)

namespace Earlier
variable (p : Earlier E G z Z K J R S x y P)
include p

lemma reverse : Earlier E G z Z J K S R y x P.reverse := by
  refine ⟨p.last,p.first,p.path.reverse,by rw [nodes_reverse]; exact p.paid,?_,?_⟩
  · rw [nodes_reverse,Set.pair_comm y x,Set.union_comm J K]
    exact p.interior
  apply List.isChain_reverse.mpr
  exact p.real.imp fun _ _ e => e.elim (fun h => .inr (.inl h))
    (fun t => t.elim Or.inl (fun a => .inr (.inr a.symm)))

lemma conn : ((restore E G z).induce (nodes P)).Connected := by
  apply chain_connected _ (List.ne_nil_of_mem p.path.start)
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro u v A B eq
  have edge := List.isChain_iff_forall_rel_of_append_cons_cons.mp p.path.chain eq
  rcases List.isChain_iff_forall_rel_of_append_cons_cons.mp p.real eq with rfl|rfl|e
  · exact .inr ⟨edge,.inl ⟨rfl,trivial⟩⟩
  · exact .inr ⟨edge,.inr ⟨rfl,trivial⟩⟩
  exact .inl e

lemma away {v : V} (m : v ∈ K) (off : y ∉ K) (seen : v ∈ nodes P) : v = x := by
  by_contra no
  exact Set.disjoint_left.mp p.interior ⟨seen,fun h => off ((h.resolve_left no : v = y) ▸ m)⟩
    (.inl m)

end Earlier
#print axioms Earlier
#print axioms Earlier.reverse
#print axioms Earlier.conn
#print axioms Earlier.away
end GNRS.Strip

namespace GNRS.Flat.Halo
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {E G P P' : SimpleGraph V}
    {Z K R J S : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {L L' Q : List V} (l : Halo E Z K R D₀ L) (j : Halo E Z J S D₁ L')
    {x y z : V}

include l in
/-- The host-connected collar connects every initial port to the
new gate rim without touching an old deletion. -/
lemma to_gate (c : (E.induce K).Connected) (m : x ∈ R) :
    ∃ v ∈ nodes L, Via E Zᶜ x v := by
  obtain ⟨v,h⟩ := Disc.inhabited l.circuit.connected
  exact ⟨v,h,Via.along c (fun _ t => Set.disjoint_left.mp l.flat.clean t)
    (l.flat.subset m) (l.rim h).1⟩

include j in
lemma earlier_inside (dis : Disjoint K J) (p : Earlier E G z Z K J R S x y Q) :
    nodes Q ⊆ l.society := by
  intro v m
  apply l.society_iff.mpr
  left
  intro h
  have eq := p.away h.1 (Set.disjoint_right.mp dis (j.flat.subset p.last)) m
  exact (l.near h).2 (eq.symm ▸ p.first)

/-- The empty second deletion leaves just the old exceptions. -/
theorem earlier_witness (dis : Disjoint K J)
    (left : (E.induce K).Connected) (right : (E.induce J).Connected)
    (p : Earlier E G z Z K J R S x y Q) :
    Witness E G z Z l.society j.society (nodes L) (nodes L') (nodes Q) := by
  have hit := p.paid.superset (Set.mem_singleton z)
  refine ⟨hit.2,hit.1,?_,Set.subset_inter (l.earlier_inside j dis p)
    (by simpa only [nodes_reverse] using j.earlier_inside l dis.symm p.reverse),p.conn,
    ⟨x,p.path.start,l.to_gate left p.first⟩,⟨y,p.path.finish,j.to_gate right p.last⟩⟩
  intro v m
  exact or_iff_not_imp_left.mpr fun ne d => ne (p.paid.subset ⟨m,d⟩)

#print axioms to_gate
#print axioms earlier_inside
#print axioms earlier_witness
end GNRS.Flat.Halo
