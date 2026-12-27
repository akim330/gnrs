import Proofs.Combinatorics.GNRSDiscMinimal

/-!
# Stable induced paths

Every component of the optional vertices of the minimum region has
all its neighbors among the mandatory vertices. If three of them
occur on the path, the component provides a bypass around the middle
one, which is impossible. Robustness rules out such a small separation.
Thus the minimum region consists of a single induced path.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S R T H : Set V} {a c x y z : V}
  {P : List V}

/-- A simple path with no edge jumping across a vertex. -/
structure Chord (G : SimpleGraph V) (a c : V) (P : List V) : Prop extends Line G a c P where
  induced : ∀ ⦃x y z⦄, [x,y,z] <+ P → ¬ G.Adj x z

lemma Chord.reverse (p : Chord G a c P) : Chord G c a P.reverse := by
  refine ⟨p.toLine.reverse, ?_⟩
  intro x y z h e
  exact p.induced (x := z) (y := y) (z := x) (by simpa using h.reverse) e.symm

lemma ends_required : a ∈ required G H a c ∧ c ∈ required G H a c :=
  ⟨fun p => p.start.2 rfl, fun p => p.finish.2 rfl⟩

lemma mandatory [Finite V] (h : Robust G S R) (partition : R ⊆ insert a (insert c T))
    (s : H ⊆ S \ T) (p : Line G a c P) (inside : nodes P ⊆ H)
    (out : ∀ x ∈ H, ∀ y ∈ S \ H, G.Adj x y → x ∈ required G H a c) :
    H ⊆ required G H a c := by
  intro v hv
  by_contra optional
  let K := required G H a c
  let D := part G (H \ K) v
  have vd : v ∈ D := mem_part G ⟨hv,optional⟩
  have sub : D ⊆ H \ K := part_sub G _ _
  have interior : D ⊆ S \ R := by
    intro u hu
    have loc := s (sub hu).1
    refine ⟨loc.1, ?_⟩
    intro ur
    rcases partition ur with rfl | rfl | ut
    · exact (sub hu).2 ends_required.1
    · exact (sub hu).2 ends_required.2
    · exact loc.2 ut
  have fixed : ports G (S \ D) D ⊆ K := by
    rintro w ⟨hw, u, du, e⟩
    have wh : w ∈ H := by_contra fun bad => (sub du).2
      (out _ (sub du).1 _ ⟨hw.1,bad⟩ e.symm)
    exact by_contra fun wk => hw.2 (part_closed du ⟨wh,wk⟩ e.symm)
  have count := h D interior ⟨v,vd⟩
  obtain ⟨x,y,z,order,hx,hy,hz⟩ := ordered_three
    (fixed.trans (required_on p inside)) (lt_trans (by decide : 2 < 3) count)
  have away : D ⊆ H \ {y} := fun w dw => ⟨(sub dw).1,
    fun e => (sub dw).2 ((show w = y from e) ▸ fixed hy)⟩
  have jump : Link G (H \ {y}) x z :=
    .inr ⟨D, away, part_connected G ⟨hv,optional⟩, hx.2, hz.2⟩
  exact bypass p inside order jump (fixed hy)

/-- Every choice of the two specified ends admitting a connection
away from T admits an induced path with all exterior components
reaching T. -/
theorem stable [Finite V] (h : Robust G S R) (partition : R ⊆ insert a (insert c T))
    (initial : Via G (S \ T) a c) :
    ∃ P, Chord G a c P ∧ nodes P ⊆ S \ T ∧ Access G (S \ nodes P) T := by
  obtain ⟨H,s,q,k,out⟩ := minimum initial
  obtain ⟨P,p,inside⟩ := q.line
  have fixed := mandatory h partition s p inside out
  have eq := Set.Subset.antisymm inside (fixed.trans (required_on p inside))
  refine ⟨P, ⟨p, ?_⟩, inside.trans s, by rwa [eq]⟩
  intro x y z order e
  exact bypass p inside order (.inl e)
    (fixed (inside (order.subset (by simp))))

#print axioms Chord.reverse
#print axioms ends_required
#print axioms mandatory
#print axioms stable
end GNRS.Disc
