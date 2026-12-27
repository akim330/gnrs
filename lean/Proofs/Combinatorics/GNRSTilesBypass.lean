import Proofs.Combinatorics.GNRSTilesBiconnected

/-!
# Bypassing a single vertex and gluing two connected pieces

It suffices to join any two neighbors of the removed vertex
without using it. For gluing, two common vertices suffice since
at least one remains after a deletion.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set Relation

universe u
variable {V : Type u} {G H K : SimpleGraph V} {S T A B : Set V} {x y z a b c d : V}
  {L M N W U O X Y : List V} {F : Set (List V)}

namespace Biconnected

/-- Convert connectivity in a generated equivalence into paths. -/
theorem follow {R : V → V → Prop} (step : ∀ x y, R x y → Via G S x y)
    (p : EqvGen R x y) : x = y ∨ Via G S x y := by
  induction p with
  | rel a b h => exact .inr (step a b h)
  | refl => exact .inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm Via.symm
  | trans a b c _ _ l r =>
    rcases l with rfl|l
    · exact r
    rcases r with rfl|r
    · exact .inr l
    exact .inr (l.trans r)

/-- A local bypass suffices for global connectivity after deletion.
At the deleted vertex, carry the assertion that all its neighbors
in the support have already been reached. -/
theorem of_links (conn : (G.induce S).Connected)
    (links : ∀ a ∈ S, ∀ x ∈ S, ∀ y ∈ S, G.Adj a x → G.Adj a y →
      Via G (S \ {a}) x y) : Biconnected G S := by
  refine ⟨conn,?_⟩
  intro a x hx xa y hy ya
  let good (v : V) := (v ≠ a → Via G (S \ {a}) x v) ∧
    (v = a → ∀ z ∈ S, G.Adj a z → Via G (S \ {a}) x z)
  suffices good y from this.1 ya
  apply propagate conn hx (P := good) ?_ ?_ hy
  · exact ⟨fun _ => Via.refl G ⟨hx,xa⟩,fun e => (xa e).elim⟩
  intro u hu v hv edge h
  constructor
  · intro ne
    by_cases ua : u = a
    · exact h.2 ua v hv (ua ▸ edge)
    exact (h.1 ua).step ⟨hv,ne⟩ edge
  rintro rfl z hz vz
  exact (h.1 edge.ne).trans (links _ hv _ hu _ hz edge.symm vz)

theorem mono (h : Biconnected G S)
    (sub : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) : Biconnected H S := by
  refine ⟨h.1.mono (fun x y => sub _ x.property _ y.property),?_⟩
  intro a x hx xa y hy ya
  obtain ⟨T,t,c,p,q⟩ := h.2 a x hx xa y hy ya
  exact ⟨T,t,c.mono (fun u v => sub _ (t u.property).1 _ (t v.property).1),p,q⟩

/-- Union with two common vertices preserves biconnectivity even
when the two pieces use independently chosen ambient graphs. -/
theorem union (g : Biconnected G S) (h : Biconnected H T)
    (p : x ∈ S ∩ T) (q : y ∈ S ∩ T) (ne : x ≠ y) : Biconnected (G ⊔ H) (S ∪ T) := by
  have l : Biconnected (G ⊔ H) S := g.mono (fun _ _ _ _ e => .inl e)
  have r : Biconnected (G ⊔ H) T := h.mono (fun _ _ _ _ e => .inr e)
  refine ⟨induce_union_connected l.1.preconnected r.1.preconnected ⟨x,p⟩,?_⟩
  intro a u hu ua v hv va
  have m : ∃ z ∈ S ∩ T, z ≠ a := by
    by_cases e : x = a
    · exact ⟨y,q,e ▸ ne.symm⟩
    exact ⟨x,p,e⟩
  obtain ⟨z,hz,za⟩ := m
  have to_z (w) (hw : w ∈ S ∪ T) (wa : w ≠ a) :
      Via (G ⊔ H) ((S ∪ T) \ {a}) w z := by
    rcases hw with hs|ht
    · exact (l.2 a w hs wa z hz.1 za).mono (fun _ m => ⟨.inl m.1,m.2⟩)
    exact (r.2 a w ht wa z hz.2 za).mono (fun _ m => ⟨.inr m.1,m.2⟩)
  exact (to_z u hu ua).trans (to_z v hv va).symm

#print axioms follow
#print axioms of_links
#print axioms mono
#print axioms union

end Biconnected
end GNRS.Tiles
