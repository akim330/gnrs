import Proofs.Combinatorics.GNRSStripStop

/-!
# Pushing an essential gate separator off the full rims

A gateway has a circuit of gates and, after fewer than k deletions,
a surviving inner barrier. Every step into the protected side first
hits a vertex of that barrier with a surviving route to a gate.
Restoring a deleted rim vertex could therefore never be essential.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {A B S T X Y D E : Set V}
    {k : ℕ} {x y z : V}


/-- A is a rim and S its selected gates. T denotes the other gates. -/
structure Gateway (G : SimpleGraph V) (A S T : Set V) (k : ℕ) : Prop where
  near : S ⊆ A
  exists_gate : S.Nonempty
  conn : (G.induce A).Connected
  guard : ∀ D : Set V, D.ncard < k → ∃ I : Set V, A ⊆ I ∧ Disjoint T I ∧
    ∀ x ∉ I, ∀ y ∈ I, G.Adj x y → y ∉ A ∧ ∃ v ∈ S, Via G Dᶜ y v

namespace Gateway
variable (a : Gateway G A S T k)
include a

/-- Follow the restoration witness from its far end. Until the
first contact with the barrier it avoids the restored vertex.
That contact already leads to a surviving gate, a contradiction. -/
theorem protects (h : Necessary G S T D) (lt : D.ncard < k) : Disjoint A D := by
  obtain ⟨I,sub,off,enter⟩ := a.guard D lt
  apply Set.disjoint_left.mpr
  intro z m d
  obtain ⟨x,hx,y,hy,P,b,c,u,v⟩ := h.restore z d
  have yi : y ∉ I := Set.disjoint_left.mp off hy
  have free : y ∈ Dᶜ := (b v).resolve_left fun e => yi (e.symm ▸ sub m)
  have no : x ∉ I ∧ Via G Dᶜ y x := by
    apply propagate (P := fun t => t ∉ I ∧ Via G Dᶜ y t) c v ⟨yi,Via.refl _ free⟩ _ u
    intro w _ t hit e p
    by_cases n : t ∈ I
    · obtain ⟨_,s,g,route⟩ := enter w p.1 t n e
      exact (h.stops s g y hy ((p.2.step route.start e).trans route).symm).elim
    exact ⟨n,p.2.step ((b hit).resolve_left fun q => n (q.symm ▸ sub m)) e⟩
  exact no.1 (sub (a.near hx))

/-- There is a gate in the same undeleted component as every rim vertex. -/
lemma gate (free : Disjoint A D) (hx : x ∈ A) : ∃ v ∈ S, Via G Dᶜ x v := by
  obtain ⟨v,p⟩ := a.exists_gate
  exact ⟨v,p,Via.along a.conn (fun _ t => Set.disjoint_left.mp free t) hx (a.near p)⟩

end Gateway

/-- The low outcome includes a witness per deleted vertex and a
separation of the full rims with this exact intersection. -/
structure Divider (G : SimpleGraph V) (A B S T D : Set V) (k : ℕ) : Prop where
  small : D.ncard < k
  test : Necessary G S T D
  clear : Disjoint (A ∪ B) D
  full : Stops G A B D

lemma Divider.cut (h : Divider G A B S T D k) :
    ∃ U W, Grid.Separation G U W ∧ A ⊆ U \ W ∧ B ⊆ W \ U ∧ U ∩ W = D :=
  h.full.separation (h.clear.mono_left subset_union_left)
    (h.clear.mono_left subset_union_right)

/-- Menger with a prescribed protected band on both sides. -/
theorem Gateway.alternative [Fintype V] (a : Gateway G A S T k) (b : Gateway G B T S k) :
    Grid.Linkage G S T k ∨ ∃ D, Divider G A B S T D k := by
  by_cases yes : Grid.Linkage G S T k
  · exact .inl yes
  obtain ⟨D,lt,h⟩ := necessary_of_few yes
  have left := a.protects h lt
  have right := b.protects h.symm lt
  refine .inr ⟨D,lt,h,Set.disjoint_union_left.mpr ⟨left,right⟩,?_⟩
  intro x hx y hy via
  obtain ⟨u,m,p⟩ := a.gate left hx
  obtain ⟨v,n,q⟩ := b.gate right hy
  exact h.stops u m v n (p.symm.trans (via.trans q))

#print axioms Gateway
#print axioms Gateway.protects
#print axioms Gateway.gate
#print axioms Divider
#print axioms Divider.cut
#print axioms Gateway.alternative
end GNRS.Strip
