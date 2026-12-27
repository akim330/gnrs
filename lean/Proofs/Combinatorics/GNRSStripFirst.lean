import Proofs.Combinatorics.GNRSStripCharge

/-!
# First contacts with a marked set

Start at a vertex of a screened window, and follow a complete
row that is free of deletions. The first marked vertex encountered
on it must be in the second buffer of that window. Any more distant
contact would violate the second jump test.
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


variable {P : SimpleGraph V} {C Y D : Set V} {x y : V}

/-- An arbitrary path to Y may be stopped at its first contact. -/
lemma first_contact (c : (G.induce C).Connected) (m : x ∈ C)
    (hit : (C ∩ Y).Nonempty) :
    ∃ v ∈ Y, Via G (C ∩ {z | z ∈ Y → z = v}) x v := by
  by_cases t : x ∈ Y
  · exact ⟨x,t,Via.refl _ ⟨m,fun _ => rfl⟩⟩
  by_contra no
  obtain ⟨w,h,z⟩ := hit
  have u : Via G (C \ Y) x w := by
    apply propagate (P := fun y => Via G (C \ Y) x y) c m (Via.refl _ ⟨m,t⟩) _ h
    intro a _ b d e p
    by_cases l : b ∈ Y
    · exact (no ⟨b,l,(p.mono (T := C ∩ {z | z ∈ Y → z = b}) (fun _ m => ⟨m.1,fun v => (m.2 v).elim⟩)).step
        ⟨d,fun _ => rfl⟩ e⟩).elim
    exact p.step ⟨d,l⟩ e
  exact u.finish.2 z

/-- Until the first exit all steps are in P. The exit itself
lies in Y, and is included. -/
lemma first_exit (c : (G.induce C).Connected) (m : x ∈ C) (hx : x ∈ D)
    (n : y ∈ C) (step : ∀ u ∈ C, ∀ v ∈ C, u ∈ D → G.Adj u v →
      P.Adj u v ∧ (v ∈ D ∨ v ∈ Y)) :
    Via P (C ∩ D) x y ∨ ∃ z ∈ Y, Via P (C ∩ (D ∪ Y)) x z := by
  refine or_iff_not_imp_right.mpr ?_
  intro no
  apply propagate (P := fun z => Via P (C ∩ D) x z) c m (Via.refl _ ⟨m,hx⟩) _ n
  intro u a v b e p
  obtain ⟨f,d|z⟩ := step u a v b p.finish.2 e
  · exact p.step ⟨b,d⟩ f
  exact (no ⟨v,z,(p.mono (T := C ∩ (D ∪ Y)) (fun _ m => ⟨m.1,.inl m.2⟩)).step ⟨b,.inr z⟩ f⟩).elim

namespace Belt.Quiet
variable (u : M.Quiet W Z i)
include u

lemma on_buffer (sub : C ⊆ S \ Z) (c : (G.induce C).Connected)
    (m : x ∈ C) (start : x ∈ M.area W i Z) (hit : (C ∩ M.marks).Nonempty) :
    ∃ y ∈ (M.layers W).zone 2 i, ∃ B ⊆ C, (G.induce B).Connected ∧ x ∈ B ∧ y ∈ B ∧
      B ∩ M.marks ⊆ (M.layers W).zone 2 i := by
  obtain ⟨y,t,B,b,r,h,k⟩ := first_contact c m hit
  have near : y ∈ (M.layers W).zone 2 i := by
    by_contra out
    have off : Disjoint (M.area W i Z ∪ B) Z := by
      apply Set.disjoint_left.mpr
      rintro _ (a|a)
      · exact (inside_area a).2
      exact (sub (b a).1).2
    obtain ⟨v,a,p⟩ := start
    have far := Set.disjoint_singleton_left.mpr out
    apply no_jump (u.clean.guard 1 (by decide)) off
      (induce_union_connected u.connected.preconnected r.preconnected ⟨x,⟨v,a,p⟩,h⟩)
      ⟨v,.inl (show v ∈ M.area W i Z from ⟨v,a,Via.refl G p.finish⟩),a⟩
      ⟨y,.inr k,rfl⟩ (Subset.rfl : (M.layers W).zone 1 i ⊆ _) far
      (singleton_subset_iff.mpr t)
    rintro w ⟨p|p,q⟩
    · exact .inl (mark_area p q)
    exact .inr ((b p).2 q)
  refine ⟨y,near,B,fun _ m => (b m).1,r,h,k,?_⟩
  rintro w ⟨m,h⟩
  rwa [(b m).2 h]

#print axioms on_buffer
end Belt.Quiet
#print axioms first_contact
#print axioms first_exit
end GNRS.Strip
