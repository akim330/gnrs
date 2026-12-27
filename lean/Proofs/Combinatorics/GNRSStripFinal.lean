import Proofs.Combinatorics.GNRSStripCrossing

/-!
# Strip selection with protected outer rows

These versions apply directly to a monotone row of rooted
transaction paths, or to a monotone linkage of two wheels.
Only the vertices charged to the chosen window are deleted.
On one wheel the bypass witnesses are supplied for every such
vertex. In reverse order the gaps theorem places their ends on
opposite complementary arcs of the active rim.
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
    {B₀ : Bend.Chord n → Set V} {W₀ : Fin w → Set V}

/-- A single active wheel. The depth bound applies equally to
the two banks, which lie on the same circuit. -/
theorem Survey.guarded_one [Finite V] (s : Survey U S K a c) (h : U.Ready S c k)
    (room : 6*p+3 ≤ k) (hw : 0 < w)
    (A : Bend.Row N o w) (sorted : Channel.Sorted o A.y rev)
    (routes : Ear.Routes H D (U.stop (a-1)) N B₀)
    (sub : D ⊆ S) (cut : D ∩ U.band a (c-a) ⊆ Set.range (U.stop (a-1)))
    (edge : ∀ x ∈ D, ∀ y ∈ D, H.Adj x y → G.Adj x y)
    (t r : ℕ) (wide : guardedWidth p t ≤ w)
    (depth : a+2*Mesh.jumpCost p+3+r ≤ c)
    (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ (M : Belt G S p w (2*k+1) k) (m : Marks M (nodes (U.wheel c).rim)),
      OnWheel s m A B₀ rev ∧ ∃ Z i x d A T X Y F u,
        Charged m (guarded t wide) Z i t x d A T X Y F ∧
        Dry s M (guarded t wide) Z i r u ∧
        ∀ z ∈ M.pay (guarded t wide) Z i,
          Nonempty (Bypass U c m (guarded t wide) Z i u z) := by
  obtain ⟨M,m,onWheel⟩ := s.single h room hw A sorted routes sub cut edge
  obtain ⟨Z,i,x,d,A,T,X,Y,F,h⟩ := onWheel.joined.charge t wide excluded
  obtain ⟨u,dry,bypass⟩ := h.witnesses onWheel depth
  exact ⟨M,m,onWheel,Z,i,x,d,A,T,X,Y,F,u,h,dry,bypass⟩

/-- Two active wheels. The deletion-free circuits may be
chosen separately within the indicated depth ranges. -/
theorem Survey.guarded_two [Finite V] (s : Survey U S K a c) (z : Survey T S J a' c')
    (h : U.Ready S c k) (h' : T.Ready S c' k)
    (room : 6*p+3 ≤ k) (hw : 0 < w)
    (up : StrictMono (Bend.clock o ∘ f)) (down : Channel.Sorted b g rev)
    (r : Channel.Across G S (U.band a (c-a) ∪ T.band a' (c'-a'))
      (U.stop (a-1) ∘ f) (T.stop (a'-1) ∘ g) W₀)
    (dis : Disjoint K J) (bands : Disjoint (U.band a (c-a)) (T.band a' (c'-a')))
    (off : Disjoint (U.band c k) (T.band c' k))
    (t r₁ r₂ : ℕ) (wide : guardedWidth p t ≤ w)
    (depth : a+2*Mesh.jumpCost p+3+r₁ ≤ c)
    (depth' : a'+2*Mesh.jumpCost p+3+r₂ ≤ c')
    (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ (M : Belt G S p w (2*k+1) k) (m : Marks M
      (nodes (U.wheel c).rim ∪ nodes (T.wheel c').rim)),
      BetweenWheels s z m o b f g W₀ rev ∧
      ∃ Z i x d A E X Y F u v, Charged m (guarded t wide) Z i t x d A E X Y F ∧
        Dry s M (guarded t wide) Z i r₁ u ∧ Dry z M (guarded t wide) Z i r₂ v := by
  obtain ⟨M,m,two⟩ := s.double z h h' room hw up down r dis bands off
  obtain ⟨Z,i,x,d,A,E,X,Y,F,h⟩ := two.joined.charge t wide excluded
  obtain ⟨_,upper⟩ := two.joined.upper
  obtain ⟨_,lower⟩ := two.joined.lower
  obtain ⟨first,second⟩ := two.receives bands
  have bound := h.small
  obtain ⟨u,u'⟩ := upper.dry h.flanked first (by omega : a+Z.card+3+r₁ ≤ c)
  obtain ⟨v,v'⟩ := lower.dry h.flanked second (by omega : a'+Z.card+3+r₂ ≤ c')
  exact ⟨M,m,two,Z,i,x,d,A,E,X,Y,F,u,v,h,u',v'⟩

#print axioms Survey.guarded_one
#print axioms Survey.guarded_two
end GNRS.Strip
