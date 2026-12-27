import Proofs.Combinatorics.GNRSStripSingle

/-!
# Strip extraction from a linkage between two wheels

Two independently oriented surveys with disjoint interior regions
are sufficient. Preserve the rotation of each old wheel separately
as well as the exact radial portions of every bar.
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


variable {W₀ : Fin w → Set V}

structure BetweenWheels (s : Survey U S K a c) (z : Survey T S J a' c')
    (m : Marks M (nodes (U.wheel c).rim ∪ nodes (T.wheel c').rim))
    (o : Fin n) (b : Fin n') (f : Fin w → Fin n) (g : Fin w → Fin n')
    (W₀ : Fin w → Set V) (rev : Bool) : Prop where
  first : U.Assigned c f false (m.pin true) (m.block true)
  second : T.Assigned c' g rev (m.pin false) (m.block false)
  traces : ∀ i : Fin w, Channel.Trace G (U.band a (c-a) ∪ T.band a' (c'-a')) (W₀ i)
    (U.stop (a-1) (f i)) (T.stop (a'-1) (g i))
    (U.leg a c (f i)) (T.leg a' c' (g i)) (m.bar i.val)
  upper : (U.wheel c).rim ~r arc (m.block true) 0 w
  lower : (T.wheel c').rim ~r Channel.read rev (arc (m.block false) 0 w)
  joined : Joined s z m o b f g rev

theorem Survey.double (s : Survey U S K a c) (z : Survey T S J a' c')
    (h : U.Ready S c k) (h' : T.Ready S c' k)
    (room : 6*p+3 ≤ k) (hw : 0 < w)
    (up : StrictMono (Bend.clock o ∘ f)) (down : Channel.Sorted b g rev)
    (r : Channel.Across G S (U.band a (c-a) ∪ T.band a' (c'-a'))
      (U.stop (a-1) ∘ f) (T.stop (a'-1) ∘ g) W₀)
    (dis : Disjoint K J) (bands : Disjoint (U.band a (c-a)) (T.band a' (c'-a')))
    (off : Disjoint (U.band c k) (T.band c' k)) :
    ∃ (M : Belt G S p w (2*k+1) k) (m : Marks M
      (nodes (U.wheel c).rim ∪ nodes (T.wheel c').rim)), BetweenWheels s z m o b f g W₀ rev := by
  obtain ⟨M,m,left,right,paths,u,v⟩ := h.pair h' room hw up down s.pos (by have := s.space; omega)
    z.pos (by have := z.space; omega) r (union_subset s.available z.available) bands off
  exact ⟨M,m,left,right,paths,u,v,Joined.two s z dis bands up down left right paths u v⟩

theorem Survey.two [Finite V] (s : Survey U S K a c) (z : Survey T S J a' c')
    (h : U.Ready S c k) (h' : T.Ready S c' k)
    (room : 6*p+3 ≤ k) (hw : 0 < w)
    (up : StrictMono (Bend.clock o ∘ f)) (down : Channel.Sorted b g rev)
    (r : Channel.Across G S (U.band a (c-a) ∪ T.band a' (c'-a'))
      (U.stop (a-1) ∘ f) (T.stop (a'-1) ∘ g) W₀)
    (dis : Disjoint K J) (bands : Disjoint (U.band a (c-a)) (T.band a' (c'-a')))
    (off : Disjoint (U.band c k) (T.band c' k))
    (t : ℕ) (wide : width p t ≤ w) (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ (M : Belt G S p w (2*k+1) k) (m : Marks M
      (nodes (U.wheel c).rim ∪ nodes (T.wheel c').rim)),
      BetweenWheels s z m o b f g W₀ rev ∧
      ∃ l x r Z d A T X Y F, Chosen m t l x r Z d A T X Y F := by
  obtain ⟨M,m,u⟩ := s.double z h h' room hw up down r dis bands off
  exact ⟨M,m,u,u.joined.choose t wide excluded⟩

#print axioms BetweenWheels
#print axioms Survey.double
#print axioms Survey.two
end GNRS.Strip
