import Proofs.Combinatorics.GNRSWidthBranch

/-!
# Join every child before the local launch operations

At a bag we first prepare the raw subtree procedure with that
bag as its exposed face. A child can be tested against a point
of the parent or any sibling subtree. These facts persist through
the attachment of all remaining children.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly SimpleGraph Finset Relation

namespace Branch

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {D : Decomposition G n}
  {b c d j : Fin (n+1)} {s : Finset (Fin (n+1))}

variable [PseudoMetricSpace V] [Fintype V]
  {H : V → ℝ} {k m r : ℕ} {M β γ : ℝ}
  {C : Setup k m r M β γ} {T : Room H} {K : Type} {P Q : Plot K C T}
  {F : Fin (n+1) → Plot K C T}


/-- Size of the exposed interface and region of a finished subtree.
The root need not expose any specific face. -/
structure Fit (D : Decomposition G n) (b : Fin (n+1)) (Q : Plot K C T) : Prop where
  whole : Q.region = region D b
  incoming : b ≠ 0 → Q.face = D.input b

/-- A parent with some children already attached. -/
structure Bundle (D : Decomposition G n) (b : Fin (n+1)) (s : Finset (Fin (n+1)))
    (F : Fin (n+1) → Plot K C T) (P : Plot K C T) : Prop where
  whole : P.region = partialRegion D b s
  face : P.face = D.bag b
  initial : (Plot.start K C T (D.bag b)).Embeds P
  keep : ∀ c ∈ s, (F c).Embeds P
  cross : ∀ c ∈ s, ∀ j, Seen D b s j → ¬ D.Below j c →
    ∀ y ∈ D.bag j, (F c).Cross P y

theorem bundle_empty (D : Decomposition G n) (b : Fin (n+1)) (F : Fin (n+1) → Plot K C T) :
    Bundle D b ∅ F (Plot.start K C T (D.bag b)) :=
  ⟨(partial_empty _ _).symm, rfl, .refl _, by simp, by simp⟩

theorem Bundle.meets (h : Bundle D b s F P) (hc : Child D b c) (fresh : c ∉ s)
    (children : ∀ d ∈ s, Child D b d) (fit : Fit D c (F c)) :
    P.region ∩ (F c).region ⊆ P.face ∩ (F c).face := by
  rw [h.whole,fit.whole,h.face,fit.incoming hc.1]
  exact overlap hc fresh children

theorem Bundle.attach (h : Bundle D b s F P) (hc : Child D b c) (fresh : c ∉ s)
    (children : ∀ d ∈ s, Child D b d) (fit : Fit D c (F c)) :
    Bundle D b (insert c s) F (Plot.glue (h.meets hc fresh children fit)) := by
  let m := h.meets hc fresh children fit
  have left := Plot.glue_left m
  have right := Plot.glue_right m
  refine ⟨?_,h.face,h.initial.trans left,?_,?_⟩
  · rw [partial_insert,← h.whole,← fit.whole]
    rfl
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact right
    · exact (h.keep d hd).trans left
  intro d hd j hj out y hy
  rcases mem_insert.mp hd with rfl | hd
  · have prev := (seen_insert.mp hj).resolve_right out
    exact Plot.cross_right m (by rw [h.whole]; exact ⟨j,prev,hy⟩)
  rcases seen_insert.mp hj with prev | below
  · exact (h.cross d hd j prev out y hy).after left
  have mem : y ∈ (F c).region := by rw [fit.whole]; exact ⟨j,below,hy⟩
  exact (Plot.cross_left m mem).before (h.keep d hd)

theorem bundle (D : Decomposition G n) (b : Fin (n+1)) (s : Finset (Fin (n+1)))
    (F : Fin (n+1) → Plot K C T) (proper : ∀ c ∈ s, Child D b c ∧ Fit D c (F c)) :
    ∃ P, Bundle D b s F P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,bundle_empty D b F⟩
  | @insert c s fresh ih =>
    have prev := fun d (hd : d ∈ s) => proper d (mem_insert_of_mem hd)
    obtain ⟨P,h⟩ := ih prev
    obtain ⟨hc,fit⟩ := proper c (mem_insert_self _ _)
    exact ⟨_,h.attach hc fresh (fun d hd => (prev d hd).1) fit⟩

/-- Updating the table outside the handled children does not
change the witnesses built so far. -/
theorem Bundle.update (h : Bundle D b s F P) {e : Fin (n+1)} (hb : e ∉ s) (Q : Plot K C T) :
    Bundle D b s (Function.update F e Q) P := by
  refine ⟨h.whole,h.face,h.initial,?_,?_⟩
  · intro c hc
    rw [Function.update_of_ne (show c ≠ e from fun ne => hb (ne ▸ hc))]
    exact h.keep c hc
  intro c hc j hj out y hy
  rw [Function.update_of_ne (show c ≠ e from fun ne => hb (ne ▸ hc))]
  exact h.cross c hc j hj out y hy

#print axioms Fit
#print axioms Bundle
#print axioms bundle_empty
#print axioms Bundle.meets
#print axioms Bundle.attach
#print axioms bundle
#print axioms Bundle.update

end Branch
end GNRS.Width
