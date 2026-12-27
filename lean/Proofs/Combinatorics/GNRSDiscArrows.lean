import Proofs.Combinatorics.GNRSDiscSeam

/-!
# Matching directed edges along an induced path

Old rim steps keep their orientation on their own side of the cut.
Every new rim step is an original graph edge. The two sides use
opposite directions of the splitting path, and therefore their
interior darts are disjoint.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {a c x y : V}
  {P O W L M : List V}

lemma Arrow.rotate (h : Arrow G S L x y) (e : L ~r M) : Arrow G S M x y :=
  ⟨h.1,h.2.1,h.2.2.1.imp_right (fun u => u.rotate e),
    fun u => h.2.2.2 (u.rotate e.symm)⟩

lemma Frame.arrow (h : Frame G S L) (long : 3 ≤ L.length) (step : Next L x y) :
    Arrow G S L x y :=
  ⟨h.inside step.left,h.inside step.right,.inr step,step.asymm h.nd long⟩

/-- Include the splitting path in the piece on each bank. -/
def region (G : SimpleGraph V) (S : Set V) (P O : List V) :=
  nodes P ∪ bank G (S \ nodes P) (nodes O)

@[simp] lemma region_reverse : region G S P.reverse O = region G S P O := by
  simp only [region,nodes_reverse]

namespace Slice

lemma arc_rotation : (a :: (W ++ c :: O)) ~r (c :: (O ++ a :: W)) :=
  List.isRotated_append (l := a :: W) (l' := c :: O)

variable (h : Slice G S a c W O P)
include h

lemma inter : region G S P O ∩ region G S P W = nodes P := by
  ext x
  constructor
  · rintro ⟨xp | xo, xp' | xw⟩
    · exact xp
    · exact xp
    · exact xp'
    · exact (Set.disjoint_left.mp h.apart xw xo).elim
  · exact fun xp => ⟨.inl xp,.inl xp⟩

lemma region_union : region G S P O ∪ region G S P W = S := by
  refine Eq.trans ?_ h.all.symm
  ext x
  simp only [region,mem_union]
  tauto

lemma outside_left (hx : x ∈ region G S P O) :
    x ∉ bank G (S \ nodes P) (nodes W) := by
  intro k
  rcases hx with hx|hx
  · exact (bank_sub G _ _ k).2 hx
  · exact Set.disjoint_left.mp h.apart k hx

lemma lift (u : Arrow G (region G S P O) (P ++ O) x y) :
    Arrow G S (a :: (W ++ c :: O)) x y := by
  obtain ⟨sx,sy,step,off⟩ := u
  refine ⟨h.side.sub sx,h.side.sub sy,?_,?_⟩
  · rcases step with e|n
    · exact .inl e
    rcases h.next.mp n with p|o
    · exact .inl (p.rel h.chord.chain)
    · exact .inr (h.next_old.mpr (.inr o))
  intro e
  rcases h.next_old.mp e with w|o
  · exact (h.old_left w).elim (h.outside_left sy) (h.outside_left sx)
  exact off (h.next.mpr (.inr o))

lemma distinct (u : Arrow G (region G S P O) (P ++ O) x y)
    (v : Arrow G (region G S P W) (P.reverse ++ W) x y) : False := by
  have xp : x ∈ nodes P := h.inter ▸ (show x ∈ region G S P O ∩ region G S P W
    from ⟨u.1,v.1⟩)
  have yp : y ∈ nodes P := h.inter ▸ (show y ∈ region G S P O ∩ region G S P W
    from ⟨u.2.1,v.2.1⟩)
  have path : Step P x y ∨ Step P y x := by
    rcases u.2.2.1 with e|n
    · exact h.chord.edge xp yp e
    rcases h.next.mp n with p|o
    · exact .inl p
    have off := Set.disjoint_left.mp h.side.off
    exact ((h.old_right o).elim (off xp) (off yp)).elim
  rcases path with p|p
  · exact v.2.2.2 (h.flip.next.mpr (.inl p.reverse))
  · exact u.2.2.2 (h.next.mpr (.inl p))

lemma which (sx : x ∈ S) (sy : y ∈ S) (e : G.Adj x y) :
    (x ∈ region G S P O ∧ y ∈ region G S P O) ∨
    (x ∈ region G S P W ∧ y ∈ region G S P W) := by
  rw [h.all] at sx sy
  rcases sx with hx | hx | hx
  · rcases sy with hy | hy | hy
    · exact .inl ⟨.inl hx,.inl hy⟩
    · exact .inl ⟨.inl hx,.inr hy⟩
    · exact .inr ⟨.inl hx,.inr hy⟩
  · exact .inl ⟨.inr hx,closed hx (by rwa [h.all]) e⟩
  · exact .inr ⟨.inr hx,closed hx (by rwa [h.all]) e⟩

end Slice

#print axioms Arrow.rotate
#print axioms Frame.arrow
#print axioms region_reverse
#print axioms Slice.arc_rotation
#print axioms Slice.inter
#print axioms Slice.region_union
#print axioms Slice.outside_left
#print axioms Slice.lift
#print axioms Slice.distinct
#print axioms Slice.which
end GNRS.Disc
