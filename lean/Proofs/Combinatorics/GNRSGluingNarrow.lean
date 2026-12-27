import Proofs.Combinatorics.GNRSSurgeryShapeStrip
import Proofs.Combinatorics.GNRSTilesMeeting
import Proofs.Combinatorics.GNRSTilesCoverage

/-!
# Narrowing the first strip by one bar on each side

The two ends of the strip are then paths of the compressed graph. The
rim of the narrower rectangle therefore uses only edges of that graph.
All other data of the extraction are inherited. The pieces cut off are
returned to the cell, and the gaps of the rim become larger.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u} {P : SimpleGraph V} {C R : Set V} {l k : ℕ}
  {pin : Bool → ℕ → V} {bar : ℕ → Set V}

/-- The middle rectangle of a division is again a strip. -/
theorem Rung.middle [Finite V] (s : Rung P C R l k pin bar) {i j : ℕ}
    (E : Division P s.T (s.box.box s.X s.Y) l (l+k+1) i j pin bar) :
    ∀ x ∈ E.B, ∀ y ∈ C \ E.B, P.Adj x y →
      x ∈ nodes (Depth.segment (pin true j) E.Q (pin false j)) ∪
        nodes (Depth.segment (pin false i) E.P.reverse (pin true i)) := by
  rintro x hx y ⟨hy,off⟩ e
  have rev : nodes (Depth.segment (pin false i) E.P.reverse (pin true i)) =
      nodes E.leftPath := by
    ext z; simp [Depth.segment]; tauto
  rw [rev]
  have xs := E.middle_sub hx
  by_cases yT : y ∈ s.T
  · rcases E.edges xs yT e with h | h | h
    · exact .inr (E.one.subset ⟨h.1,hx⟩)
    · exact (off h.2).elim
    exact .inl (E.two.subset ⟨hx,h.1⟩)
  -- An exit of the whole strip lies on one of its two ends.
  have m := s.exit x xs y ⟨hy,yT⟩ e
  obtain ⟨p,q⟩ := E.flanks
  rcases m with m | m
  · exact (Set.disjoint_left.mp q m (.inr hx)).elim
  exact (Set.disjoint_left.mp p m (.inl hx)).elim

/-- Remove the first and the last bar from the strip. -/
theorem Rung.inner [Finite V] (s : Rung P C R l (k+2) pin bar) :
    ∃ (s' : Rung P C R (l+1) k pin bar) (U₀ U₂ O₀ O₂ : List V), s'.T ⊆ s.T ∧
      s.box.U = U₀ ++ s'.box.a :: (s'.box.U ++ s'.box.b :: U₂) ∧
      s.box.O = O₂ ++ s'.box.c :: (s'.box.O ++ s'.box.r :: O₀) ∧
      Line P s'.box.b s'.box.c (Depth.segment s'.box.b s'.X s'.box.c) ∧
      Line P s'.box.r s'.box.a (Depth.segment s'.box.r s'.Y s'.box.a) := by
  obtain ⟨E⟩ := s.ladder.divide (i := l+1) (j := l+k+2) (by omega) (by omega) (by omega)
  have mid := E.middle
  have w : l+k+2 = l+1+k+1 := by omega
  refine ⟨{
    box := E.middleBox
    T := E.B
    X := E.Q
    Y := E.P.reverse
    ladder := by rw [← w]; exact mid
    sub := E.middle_sub.trans s.sub
    meet := (E.meet s.meet).2.1
    exit := s.middle E
    a := rfl
    b := by rw [← w]
    c := by rw [← w]
    r := rfl },E.U₀,E.U₂,E.O₀,E.O₂,E.middle_sub,E.upper,E.lower,E.right_line,?_⟩
  have := E.left_line.reverse
  simpa [Depth.segment] using this

section Extract
variable [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V} {n d c room : ℕ}
  {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim} {rev : Bool}

/-- The two ends of the strip are paths of the compressed graph. -/
structure Extract.Framed (x : Extract a h W K rev k room) : Prop where
  right : Line (pressed h.rest (T ∩ h.society) W (K ∩ h.society)) x.rung.box.b x.rung.box.c
    (Depth.segment x.rung.box.b x.rung.X x.rung.box.c)
  left : Line (pressed h.rest (T ∩ h.society) W (K ∩ h.society)) x.rung.box.r x.rung.box.a
    (Depth.segment x.rung.box.r x.rung.Y x.rung.box.a)

/-- Give up the outermost bars to obtain a strip with this property. -/
theorem Extract.inner (x : Extract a h W K rev (k+2) room) :
    ∃ x' : Extract a h W K rev k room, x'.Framed ∧ x'.rung.T ⊆ x.rung.T ∧
      x'.trim = x.trim ∧ x'.N = x.N ∧ x'.B = x.B := by
  obtain ⟨s,U₀,U₂,O₀,O₂,sub,up,low,right,left⟩ := x.rung.inner
  have tr : ∀ j (jw : j < x.w), x.l+1 < j → j < x.l+1+k+1 →
      x.bar j ⊆ x.B {x.row.x ⟨j,jw⟩,x.row.y ⟨j,jw⟩} :=
    fun j jw lo hi => x.trace j jw (by omega) (by omega)
  have last := x.last
  cases rev with
  | true =>
    have o := x.order
    simp only [ite_true] at o
    refine ⟨{ x with
      l := x.l+1
      first := by omega
      last := by omega
      rung := s
      trace := tr
      A := U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.c :: O₂)
      A' := O₀ ++ x.rung.box.r :: (x.A' ++ x.rung.box.a :: U₀)
      long := by simp
      long' := by simp
      order := by
        simp only [ite_true]
        refine o.trans (.inl ?_)
        rw [up,low]
        have := List.isRotated_append (l := x.rung.box.a :: U₀)
          (l' := s.box.a :: (s.box.U ++ s.box.b :: (U₂ ++ x.rung.box.b :: (x.A ++
            x.rung.box.c :: (O₂ ++ s.box.c :: (s.box.O ++ s.box.r :: (O₀ ++
              x.rung.box.r :: x.A'))))))) 
        simpa [Depth.Strip.four] using this
      bypass := fun r z hz => by
        obtain ⟨p,hp,q,hq,Q,g⟩ := x.bypass r z hz
        exact ⟨p,by simp [hp],q,by simp [hq],Q,g.1,g.2.1,g.2.2.1,g.2.2.2.1,
          g.2.2.2.2.mono_right sub⟩ },⟨right,left⟩,sub,rfl,rfl,rfl⟩
  | false =>
    have o := x.order
    simp only [Bool.false_eq_true,ite_false] at o
    refine ⟨{ x with
      l := x.l+1
      first := by omega
      last := by omega
      rung := s
      trace := tr
      A := U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.r :: O₀.reverse)
      A' := O₂.reverse ++ x.rung.box.c :: (x.A' ++ x.rung.box.a :: U₀)
      long := by simp
      long' := by simp
      order := by
        simp only [Bool.false_eq_true,ite_false]
        refine o.trans (.inl ?_)
        rw [up,low]
        have := List.isRotated_append (l := x.rung.box.a :: U₀)
          (l' := s.box.a :: (s.box.U ++ s.box.b :: (U₂ ++ x.rung.box.b :: (x.A ++
            x.rung.box.r :: (O₀.reverse ++ s.box.r :: (s.box.O.reverse ++ s.box.c ::
              (O₂.reverse ++ x.rung.box.c :: x.A')))))))
        simpa [Depth.Strip.four] using this
      bypass := fun r => by simp at r },⟨right,left⟩,sub,rfl,rfl,rfl⟩

end Extract

#print axioms Rung.middle
#print axioms Rung.inner
#print axioms Extract.inner
end GNRS.Tiles
