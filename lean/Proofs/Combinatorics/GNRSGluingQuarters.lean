import Proofs.Combinatorics.GNRSGluingSeam

/-!
# The rim cut both by a strip and by an annulus

A strip meets the rim in two arcs U and V. It is divided by two bars
with ends p, q in U and p', q' in V. The annulus is divided by radial
paths starting at s, t between p, q and at s', t' between p', q'. We
list the rim once with all these points. The formulas for the four gaps
of the annulus follow. For a crosscap V is the lower side of the strip
read backwards.
-/

noncomputable section
namespace GNRS.Tiles
open List Depth.Strip

variable {α : Type*} {R L A A' U V U₀ U₁ U₂ V₀ V₁ V₂ S S' B D : List α}
  {a b a' b' p q p' q' s t s' t' : α}

/-- An arc may be read off any presentation of the cyclic list. -/
theorem Arc.of_append {I J X : List α} (h : R ~r I ++ p :: (X ++ q :: J)) : Arc R p X q := by
  refine ⟨J ++ I,h.trans ?_⟩
  simpa using List.isRotated_append (l := I) (l' := p :: (X ++ q :: J))

/-- The same when the arc passes the beginning of the presentation. -/
theorem Arc.of_wrap {I J X : List α} (h : R ~r I ++ q :: (J ++ p :: X)) :
    Arc R p (X ++ I) q := by
  refine ⟨J,h.trans ?_⟩
  simpa using List.isRotated_append (l := I ++ q :: J) (l' := p :: X)

/-- Both ends of the strip lie on this rim. -/
theorem quarters (nd : R.Nodup) (rot : R ~r L) (order : R ~r four a U b A a' V b' A')
    (up : U = U₀ ++ p :: (U₁ ++ q :: U₂)) (down : V = V₀ ++ p' :: (V₁ ++ q' :: V₂))
    (first : [p,s,t,q] <+ L) (second : [p',s',t',q'] <+ L)
    (outer : R ~r four s S t B s' S' t' D) :
    ∃ B₀ B₁ D₀ D₁, U₁ = D₁ ++ s :: (S ++ t :: B₀) ∧ V₁ = B₁ ++ s' :: (S' ++ t' :: D₀) ∧
      B = B₀ ++ q :: (U₂ ++ b :: (A ++ a' :: (V₀ ++ p' :: B₁))) ∧
      D = D₀ ++ q' :: (V₂ ++ b' :: (A' ++ a :: (U₀ ++ p :: D₁))) := by
  subst up down
  obtain ⟨x,-,y,-⟩ := Arc.four order
  obtain ⟨i,j,k,l⟩ := Arc.four outer
  obtain ⟨D₁,B₀,rfl⟩ := x.parts.2.parts.1.split_known nd rot first i
  obtain ⟨B₁,D₀,rfl⟩ := y.parts.2.parts.1.split_known nd rot second k
  refine ⟨B₀,B₁,D₀,D₁,rfl,rfl,?_,?_⟩
  · apply j.unique nd
    apply Arc.of_append (I := a :: (U₀ ++ p :: (D₁ ++ s :: S)))
      (J := S' ++ t' :: (D₀ ++ q' :: (V₂ ++ b' :: A')))
    simpa [four] using order
  apply l.unique nd
  have e := Arc.of_wrap (R := R) (p := t') (q := s) (I := a :: (U₀ ++ p :: D₁))
    (X := D₀ ++ q' :: (V₂ ++ b' :: A'))
    (J := S ++ t :: (B₀ ++ q :: (U₂ ++ b :: (A ++ a' :: (V₀ ++ p' :: (B₁ ++ s' :: S'))))))
    (by simpa [four] using order)
  simpa using e

/-- Only one end of the strip lies on this rim. -/
theorem half_rim (nd : R.Nodup) (rot : R ~r L) (order : R ~r two a U b A)
    (up : U = U₀ ++ p :: (U₁ ++ q :: U₂)) (first : [p,s,t,q] <+ L)
    (outer : R ~r two s S t B) :
    ∃ B₀ D₁, U₁ = D₁ ++ s :: (S ++ t :: B₀) ∧
      B = B₀ ++ q :: (U₂ ++ b :: (A ++ a :: (U₀ ++ p :: D₁))) := by
  subst up
  obtain ⟨x,-⟩ := Arc.two order
  obtain ⟨i,j⟩ := Arc.two outer
  obtain ⟨D₁,B₀,rfl⟩ := x.parts.2.parts.1.split_known nd rot first i
  refine ⟨B₀,D₁,rfl,?_⟩
  apply j.unique nd
  have e := Arc.of_wrap (R := R) (p := t) (q := s) (I := a :: (U₀ ++ p :: D₁))
    (X := B₀ ++ q :: (U₂ ++ b :: A)) (J := S) (by simpa [two] using order)
  simpa using e

#print axioms Arc.of_append
#print axioms Arc.of_wrap
#print axioms quarters
#print axioms half_rim
end GNRS.Tiles
