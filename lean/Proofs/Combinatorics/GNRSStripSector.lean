import Proofs.Combinatorics.GNRSStripBracket

/-!
# Private reserves for all horizontal arcs

The middle arcs needed in a window are subsets of the sectors
between its two extreme bars. Distinct windows have disjoint
sectors. Thus each deletion spoils at most one reserve, including
when several banks use the same wheel.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {n d a c w : ℕ}
    {U : Channel G n d} {S K : Set V} {o i j p q : Fin n}
    {t : ℕ} {f g : Fin w → Fin n}

/-- Reserve whole wheel blocks at every intermediate level.
The radial paths on the selected columns are already marked. -/
def hold (U : Channel G n d) (a c : ℕ) (o i j : Fin n) :=
  {x | ∃ t, a < t ∧ t < c ∧ x ∈ sector (U.wheel t) o i j}

lemma hold_sub : hold U a c o i j ⊆ U.band (a+1) (c-(a+1)) := by
  rintro x ⟨t,lo,hi,k,_,m⟩
  exact .inl ⟨t,lo,by omega,(U.wheel t).sub k m⟩

lemma held (at' : a < t) (tc : t < c) :
    sector (U.wheel t) o i j ⊆ hold U a c o i j :=
  fun _ h => ⟨t,at',tc,h⟩

lemma hold_dis (cd : c ≤ d) (sep : Disjoint (spread o i j) (spread o p q)) :
    Disjoint (hold U a c o i j) (hold U a c o p q) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨r,_,rc,k,s,m⟩ ⟨t,_,tc,l,h,b⟩
  by_cases e : r = t
  · subst t
    have ne : k ≠ l := fun eq => Set.disjoint_left.mp sep s (eq.symm ▸ h)
    exact Set.disjoint_left.mp ((U.wheel r).apart k l ne) m b
  exact Set.disjoint_left.mp (U.apart r (by omega) t (by omega) e)
    ((U.wheel r).sub _ m) ((U.wheel t).sub _ b)

lemma hold_inside (s : Survey U S K a c) : hold U a c o i j ⊆ K :=
  hold_sub.trans (s.interior (by omega) (by have := s.space; omega))

lemma spread_dis (h : ∀ i j, Bend.clock o (f i) < Bend.clock o (g j))
    (i j p q : Fin w) : Disjoint (spread o (f i) (f j)) (spread o (g p) (g q)) := by
  apply Set.disjoint_left.mpr
  have a := offset_mono o (h i p)
  have b := offset_mono o (h i q)
  have c := offset_mono o (h j p)
  have d := offset_mono o (h j q)
  simp only [spread,mem_ofPred_eq]
  intro
  omega

#print axioms hold
#print axioms hold_sub
#print axioms held
#print axioms hold_dis
#print axioms hold_inside
#print axioms spread_dis
end GNRS.Strip
