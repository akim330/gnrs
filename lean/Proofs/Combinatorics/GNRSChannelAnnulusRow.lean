import Proofs.Combinatorics.GNRSChannelAnnulusExtend
import Proofs.Combinatorics.GNRSChannelAnnulusBelt
import Proofs.Combinatorics.GNRSEarRoutes

/-!
# A marked belt from an ordered subtransaction at the inner roots

The host of the original reserves may differ from the graph used
for the belt. It suffices that the edges in the reserves are still
available, and that their original domain meets the reserved band
only at the prescribed roots.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List Strip

variable {V : Type*} {G H : SimpleGraph V} {w n d a c k p n' d' a' c' : ℕ}
  {S D E : Set V} {U : Channel G n d} {T : Channel G n' d'}
  {M : Bend.Family n} {o : Fin n} {B : Bend.Chord n → Set V} {u : Fin n → V}
  {rev : Bool} {W : Fin w → Set V} {f : Fin w → Fin n} {g : Fin w → Fin n'}
  {o' : Fin n'}

/-- Narrow an entire transaction to a chosen row, preserving its
original connected reserves. -/
theorem Across.of_routes (A : Bend.Row M o w)
    (routes : Ear.Routes H D u M B) (sub : D ⊆ S) (cut : D ∩ E ⊆ Set.range u)
    (edge : ∀ x ∈ D, ∀ y ∈ D, H.Adj x y → G.Adj x y) :
    Across G S E (u ∘ A.x) (u ∘ A.y) (fun i => B {A.x i,A.y i}) := by
  have r (i) := routes.route _ (A.chord i)
  refine ⟨fun i => (r i).sub.trans sub,?_,fun i => ((r i).ends _).mpr (by simp),
    fun i => ((r i).ends _).mpr (by simp),?_,?_⟩
  · intro i
    exact (r i).conn.mono fun x y h => edge x ((r i).sub x.property) y ((r i).sub y.property) h
  · intro i z hz m
    obtain ⟨j,rfl⟩ := cut ⟨(r i).sub hz,m⟩
    have t := ((r i).ends j).mp hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    exact t.imp (congrArg u) (congrArg u)
  intro i j ne
  apply routes.disjoint _ (A.chord i) _ (A.chord j)
  intro e
  have t : A.x i ∈ ({A.x j,A.y j} : Bend.Chord n) := by rw [← e]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at t
  exact ne (A.first.injective (congrArg (Bend.clock o) (t.resolve_right (A.distinct i j))))

/-- A monotone row on a single wheel. This includes both orders
of the second bank, with the same literal path guarantees. -/
theorem Ready.row (h : U.Ready S c k) (room : 6*p+3 ≤ k) (hw : 0 < w)
    (A : Bend.Row M o w) (sorted : Sorted o A.y rev)
    (ha : 1 ≤ a) (ac : a ≤ c)
    (routes : Ear.Routes H D (U.stop (a-1)) M B)
    (sub : D ⊆ S) (band : U.band a (c-a) ⊆ S)
    (cut : D ∩ U.band a (c-a) ⊆ Set.range (U.stop (a-1)))
    (edge : ∀ x ∈ D, ∀ y ∈ D, H.Adj x y → G.Adj x y) :
    ∃ (N : Belt G S p w (2*k+1) k) (m : Marks N (nodes (U.wheel c).rim)),
      U.Assigned c A.x false (m.pin true) (m.block true) ∧
      U.Assigned c A.y rev (m.pin false) (m.block false) ∧
      (∀ i : Fin w, Trace G (U.band a (c-a)) (B {A.x i,A.y i})
        (U.stop (a-1) (A.x i)) (U.stop (a-1) (A.y i))
        (U.leg a c (A.x i)) (U.leg a c (A.y i)) (m.bar i.val)) ∧
      (U.wheel c).rim ~r (arc (m.block true) 0 w ++ read rev (arc (m.block false) 0 w)) := by
  have r := Across.of_routes A routes sub cut edge
  obtain ⟨P,bars,trace⟩ := r.one ha ac (by have := h.room; omega) band (fun i => A.distinct i i)
  obtain ⟨N,m,l,t,b,rot⟩ := h.one room hw A.first sorted A.apart bars
  exact ⟨N,m,l,t,fun i => by rw [b i]; exact trace i,rot⟩

/-- Two separate channels, with the same guarantees on each bank. -/
theorem Ready.pair (h : U.Ready S c k) (h' : T.Ready S c' k)
    (room : 6*p+3 ≤ k) (hw : 0 < w)
    (up : StrictMono (Bend.clock o ∘ f)) (down : Sorted o' g rev)
    (ha : 1 ≤ a) (ac : a ≤ c) (ha' : 1 ≤ a') (ac' : a' ≤ c')
    (r : Across G S (U.band a (c-a) ∪ T.band a' (c'-a'))
      (U.stop (a-1) ∘ f) (T.stop (a'-1) ∘ g) W)
    (sub : U.band a (c-a) ∪ T.band a' (c'-a') ⊆ S)
    (dis : Disjoint (U.band a (c-a)) (T.band a' (c'-a')))
    (off : Disjoint (U.band c k) (T.band c' k)) :
    ∃ (N : Belt G S p w (2*k+1) k)
      (m : Marks N (nodes (U.wheel c).rim ∪ nodes (T.wheel c').rim)),
      U.Assigned c f false (m.pin true) (m.block true) ∧
      T.Assigned c' g rev (m.pin false) (m.block false) ∧
      (∀ i : Fin w, Trace G (U.band a (c-a) ∪ T.band a' (c'-a')) (W i)
        (U.stop (a-1) (f i)) (T.stop (a'-1) (g i))
        (U.leg a c (f i)) (T.leg a' c' (g i)) (m.bar i.val)) ∧
      (U.wheel c).rim ~r arc (m.block true) 0 w ∧
      (T.wheel c').rim ~r read rev (arc (m.block false) 0 w) := by
  obtain ⟨P,bars,trace⟩ := r.two ha ac (by have := h.room; omega)
    ha' ac' (by have := h'.room; omega) sub dis
  obtain ⟨N,m,l,t,b,rot,rot'⟩ := h.two h' room hw off up down bars
  exact ⟨N,m,l,t,fun i => by rw [b i]; exact trace i,rot,rot'⟩

#print axioms Across.of_routes
#print axioms Ready.row
#print axioms Ready.pair

end GNRS.Flat.Channel
