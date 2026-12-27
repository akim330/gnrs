import Proofs.Combinatorics.GNRSRouteRing

/-!
# Preservation of cyclic order through arbitrary augmentations

Cyclic order is a ternary relation. It is enough to check a move
of the middle port of a triple and then rotate the indices. A
reversal would require two untouched ports on opposite sides.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route.Rack
open SimpleGraph Disc Bend Set

variable {V ι : Type*} {n : ℕ} {G H : SimpleGraph V} {I Y : Set V}
  {f : Fin n → V} {r : ι → V}
  {P Q : Rack H (Set.range f) Y r}

lemma middle {a b c d : Fin n} (h : Between a b c)
    (u : a ≠ d) (v : d ≠ c) (nojump : Between b c d → Between d a b → False) :
    Between a d c := by
  by_contra bad
  apply nojump <;> unfold Between at * <;> omega

lemma middle_slide (b : Band G H I f) (t : Tails G I Y r)
    (i : ι) (same : ∀ j, j ≠ i → Q.arm j = P.arm j)
    (j k : ι) (h : Between (P.foot j) (P.foot i) (P.foot k)) :
    Between (Q.foot j) (Q.foot i) (Q.foot k) := by
  have u : j ≠ i := fun e => h.distinct.1 (congrArg P.foot e)
  have v : i ≠ k := fun e => h.distinct.2.1 (congrArg P.foot e)
  have eq (x) (ne : x ≠ i) : Q.foot x = P.foot x := b.inj (by
    rw [Q.foot_eq x,P.foot_eq x,same x ne])
  refine middle (b := P.foot i) ?_ (Q.foot_inj.ne u) (Q.foot_inj.ne v) ?_ <;>
    rw [eq j u,eq k v.symm]
  · exact h
  exact no_jump b t i same k j

lemma slide_order (b : Band G H I f) (t : Tails G I Y r)
    (m : Slide P Q) (i j k : ι) (h : Between (P.foot i) (P.foot j) (P.foot k)) :
    Between (Q.foot i) (Q.foot j) (Q.foot k) := by
  obtain ⟨x,same,_⟩ := m
  by_cases ix : i = x
  · subst x
    exact (middle_slide b t i same k j h.rotate.rotate).rotate
  by_cases jx : j = x
  · subst x
    exact middle_slide b t j same i k h
  by_cases kx : k = x
  · subst x
    exact (middle_slide b t k same j i h.rotate).rotate.rotate
  have eq (a) (ne : a ≠ x) : Q.foot a = P.foot a := b.inj (by
    rw [Q.foot_eq a,P.foot_eq a,same a ne])
  rwa [eq i ix,eq j jx,eq k kx]

/-- Protected continuations through an annulus preserve every
cyclic triple of the original labels. No bound on the number of
moves is required. -/
theorem moves_order (b : Band G H I f) (t : Tails G I Y r)
    (m : Moves P Q) (i j k : ι) (h : Between (P.foot i) (P.foot j) (P.foot k)) :
    Between (Q.foot i) (Q.foot j) (Q.foot k) := by
  induction m with
  | refl => exact h
  | tail _ s ih => exact slide_order b t s i j k ih


#print axioms middle
#print axioms middle_slide
#print axioms slide_order
#print axioms moves_order

end GNRS.Route.Rack
