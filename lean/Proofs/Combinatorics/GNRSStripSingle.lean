import Proofs.Combinatorics.GNRSStripOrders

/-!
# Strip extraction from a monotone rooted transaction

The transaction is given at row a, and every reserve meets
the band only at its assigned roots. At the active wheel c both
the rim order and every extended bar are retained in the output.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R J Z : Set V}
    {p w h k n d a c q n' d' a' c' : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {T : Channel G n' d'} {z : Survey T S J a' c'}
    {M : Belt G S p w h k} {m : Marks M R} {rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q} {A B : List V} {W : Blocks w q}
    {b : Fin n'} {g : Fin w → Fin n'}


variable {H : SimpleGraph V} {D : Set V} {N : Bend.Family n}
    {B₀ : Bend.Chord n → Set V}

/-- Keep the complete row of rooted bars and their two wheel
orders, so that horizontal narrowing can still use all bar traces. -/
structure OnWheel (s : Survey U S K a c) (m : Marks M (nodes (U.wheel c).rim))
    (A : Bend.Row N o w) (B₀ : Bend.Chord n → Set V) (rev : Bool) : Prop where
  sorted : Channel.Sorted o A.y rev
  first : U.Assigned c A.x false (m.pin true) (m.block true)
  second : U.Assigned c A.y rev (m.pin false) (m.block false)
  traces : ∀ i : Fin w, Channel.Trace G (U.band a (c-a)) (B₀ {A.x i,A.y i})
    (U.stop (a-1) (A.x i)) (U.stop (a-1) (A.y i))
    (U.leg a c (A.x i)) (U.leg a c (A.y i)) (m.bar i.val)
  order : (U.wheel c).rim ~r
    (arc (m.block true) 0 w ++ Channel.read rev (arc (m.block false) 0 w))

theorem OnWheel.joined {A : Bend.Row N o w} {m : Marks M (nodes (U.wheel c).rim)}
    (r : OnWheel s m A B₀ rev) : Joined s s m o o A.x A.y rev :=
  Joined.one s A.first r.sorted A.apart r.first r.second r.traces r.order

theorem Survey.single (s : Survey U S K a c) (h : U.Ready S c k)
    (room : 6*p+3 ≤ k) (hw : 0 < w)
    (A : Bend.Row N o w) (sorted : Channel.Sorted o A.y rev)
    (routes : Ear.Routes H D (U.stop (a-1)) N B₀)
    (sub : D ⊆ S) (cut : D ∩ U.band a (c-a) ⊆ Set.range (U.stop (a-1)))
    (edge : ∀ x ∈ D, ∀ y ∈ D, H.Adj x y → G.Adj x y) :
    ∃ (M : Belt G S p w (2*k+1) k) (m : Marks M (nodes (U.wheel c).rim)),
      OnWheel s m A B₀ rev := by
  obtain ⟨M,m,u,v,q,rot⟩ := h.row room hw A sorted s.pos (by have := s.space; omega)
    routes sub s.available cut edge
  exact ⟨M,m,sorted,u,v,q,rot⟩

theorem Survey.one [Finite V] (s : Survey U S K a c) (h : U.Ready S c k)
    (room : 6*p+3 ≤ k) (hw : 0 < w)
    (A : Bend.Row N o w) (sorted : Channel.Sorted o A.y rev)
    (routes : Ear.Routes H D (U.stop (a-1)) N B₀)
    (sub : D ⊆ S) (cut : D ∩ U.band a (c-a) ⊆ Set.range (U.stop (a-1)))
    (edge : ∀ x ∈ D, ∀ y ∈ D, H.Adj x y → G.Adj x y)
    (t : ℕ) (wide : width p t ≤ w) (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ (M : Belt G S p w (2*k+1) k) (m : Marks M (nodes (U.wheel c).rim)),
      OnWheel s m A B₀ rev ∧ ∃ l x r Z d A T X Y F, Chosen m t l x r Z d A T X Y F := by
  obtain ⟨M,m,r⟩ := s.single h room hw A sorted routes sub cut edge
  exact ⟨M,m,r,r.joined.choose t wide excluded⟩

#print axioms OnWheel
#print axioms OnWheel.joined
#print axioms Survey.single
#print axioms Survey.one
end GNRS.Strip
