import Proofs.Combinatorics.GNRSFlatPack

/-!
# Clearing unused windows with one vertex per packed path

The two endpoints of a path exclude at most two windows. One more
window can be excluded for the exceptional incoming core and one for
the window containing the chosen contact vertex. All remaining
windows have clean buffers and no surviving jump from their core.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat.Windows
open SimpleGraph Disc

variable {V ι : Type*} {G : SimpleGraph V} {T : Set V}
  {W : Windows T ι} {P : Finset (W.Arc G)}

/-- At an isolated window, a connected path from the core to any mark
outside the buffer, otherwise avoiding marks, must meet Z. -/
def Isolated (G : SimpleGraph V) (W : Windows T ι) (Z : Set V) (i : ι) : Prop :=
  Disjoint (W.box i) Z ∧ ∀ ⦃x y U⦄, W.Jump G i x y U → Disjoint U Z → False

/-- Assign a vertex to the unique window whose buffer contains it,
if such a window exists. -/
private theorem owner (W : Windows T ι) (v : V) (fallback : ι) :
    ∃ i, ∀ j, v ∈ W.box j → j = i := by
  by_cases some : ∃ i, v ∈ W.box i
  · obtain ⟨i,hi⟩ := some
    exact ⟨i,fun j hj => by_contra fun ne => Set.disjoint_left.mp (W.apart j i ne) hj hi⟩
  exact ⟨fallback,fun j hj => (some ⟨j,hj⟩).elim⟩

theorem Best.screen (h : Best P) :
    ∃ (Z : Finset V) (E : Finset ι), Z.card ≤ P.card ∧ E.card ≤ 4*P.card ∧
      ∀ i ∉ E, W.Isolated G Z i := by
  have pick (a : W.Arc G) : ∃ i z, ∀ j t, a ∈ P → Contact P a j t → j = i ∨ t = z := by
    by_cases ha : a ∈ P
    · obtain ⟨i,z,h⟩ := h.exception a ha
      exact ⟨i,z,fun j t _ => h j t⟩
    exact ⟨a.id,a.x,fun _ _ e => (ha e).elim⟩
  choose exc cut protect using pick
  choose last ends using fun a : W.Arc G => owner W a.y a.id
  choose hit marks using fun a : W.Arc G => owner W (cut a) a.id
  let Z := P.image cut
  let E := P.image Arc.id ∪ P.image last ∪ P.image exc ∪ P.image hit
  refine ⟨Z,E,?_,?_,?_⟩
  · exact Finset.card_image_le
  · have bound (f : W.Arc G → ι) : (P.image f).card ≤ P.card := Finset.card_image_le
    have s := Finset.card_union_le (P.image Arc.id) (P.image last)
    have t := Finset.card_union_le (P.image Arc.id ∪ P.image last) (P.image exc)
    have u := Finset.card_union_le (P.image Arc.id ∪ P.image last ∪ P.image exc) (P.image hit)
    have a := bound Arc.id
    have b := bound last
    have c := bound exc
    have d := bound hit
    unfold E
    omega
  intro i hi
  simp only [E,Finset.mem_union,not_or] at hi
  obtain ⟨⟨⟨first,second⟩,other⟩,away⟩ := hi
  have fresh : Fresh P i := by
    intro a ha
    constructor
    · intro mem
      have eq : a.id = i := by
        by_contra ne
        exact Set.disjoint_left.mp (W.apart a.id i ne) (W.inside _ a.jump.start) mem
      exact first (Finset.mem_image.mpr ⟨a,ha,eq⟩)
    exact fun e => second (Finset.mem_image.mpr ⟨a,ha,(ends a i e).symm⟩)
  constructor
  · apply Set.disjoint_left.mpr
    intro z mem hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (show z ∈ P.image cut from hz)
    exact away (Finset.mem_image.mpr ⟨a,ha,(marks a i mem).symm⟩)
  intro x y U jump free
  obtain ⟨a,ha,z,hz,c⟩ := h.hit jump fresh
  rcases protect a i z ha c with eq | eq
  · exact other (Finset.mem_image.mpr ⟨a,ha,eq.symm⟩)
  exact Set.disjoint_left.mp free hz (show z ∈ P.image cut from
    Finset.mem_image.mpr ⟨a,ha,eq.symm⟩)

/-- Threshold version with no finiteness assumption on the graph.
We maximize over possible cardinalities when they are bounded. -/
theorem pack_or_screen (G : SimpleGraph V) (W : Windows T ι) (k : ℕ) :
    (∃ P : Finset (W.Arc G), Packed P ∧ k ≤ P.card) ∨
    (∃ (Z : Finset V) (E : Finset ι), Z.card < k ∧ E.card < 4*k ∧
      ∀ i ∉ E, W.Isolated G Z i) := by
  by_cases many : ∃ P : Finset (W.Arc G), Packed P ∧ k ≤ P.card
  · exact .inl many
  let test (m : ℕ) := ∃ P : Finset (W.Arc G), Packed P ∧ P.card = m
  have zero : test 0 := ⟨∅,fun _ _ h => (Finset.notMem_empty _ h).elim,rfl⟩
  have cap (P : Finset (W.Arc G)) (good : Packed P) : P.card < k :=
    lt_of_not_ge (fun e => many ⟨P,good,e⟩)
  obtain ⟨P,ok,eq⟩ := Nat.findGreatest_spec (P := test) (Nat.zero_le k) zero
  have best : Best P := by
    refine ⟨ok,?_⟩
    intro Q hq
    rw [eq]
    exact Nat.le_findGreatest (cap _ hq).le ⟨Q,hq,rfl⟩
  obtain ⟨Z,E,small,bound,out⟩ := best.screen
  have size := cap P ok
  exact .inr ⟨Z,E,by omega,by omega,out⟩

#print axioms Best.screen
#print axioms pack_or_screen

end GNRS.Flat.Windows
