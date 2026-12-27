import Proofs.Combinatorics.GNRSDiscArrows

/-!
# The two subdisks use every required dart

An edge of one side is used in the prescribed direction unless it
reverses a boundary step. If that step is on the cutting path, the
opposite side uses the required direction instead.
-/

noncomputable section
namespace GNRS.Disc.Slice
open SimpleGraph Set List

variable {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V} {a c x y : V}
  {P O W : List V} (h : Slice G S a c W O P)
include h

lemma right_dart (e : Next (P ++ O) x y) : Arrow G (region G S P O) (P ++ O) x y :=
  h.right_frame.arrow h.long e

lemma left_dart (e : Next (P.reverse ++ W) x y) :
    Arrow G (region G S P W) (P.reverse ++ W) x y := by
  simpa only [region_reverse] using h.flip.right_dart e

lemma descend (u : Arrow G S (a :: (W ++ c :: O)) x y)
    (sx : x ∈ region G S P O) (sy : y ∈ region G S P O) (e : G.Adj x y) :
    Arrow G (region G S P O) (P ++ O) x y ∨
    Arrow G (region G S P W) (P.reverse ++ W) x y := by
  by_cases k : Next (P ++ O) y x
  · rcases h.next.mp k with p|o
    · exact .inr (h.left_dart (h.flip.next.mpr (.inl p.reverse)))
    · exact (u.2.2.2 (h.next_old.mpr (.inr o))).elim
  exact .inl ⟨sx,sy,.inl e,k⟩

theorem arrows : Arrow G S (a :: (W ++ c :: O)) x y ↔
    Arrow G (region G S P O) (P ++ O) x y ∨
    Arrow G (region G S P W) (P.reverse ++ W) x y := by
  constructor
  · intro u
    rcases u.2.2.1 with e|n
    · rcases h.which u.1 u.2.1 e with ⟨sx,sy⟩|⟨sx,sy⟩
      · exact h.descend u sx sy e
      have k := h.flip.descend (u.rotate arc_rotation)
      simp only [region_reverse,List.reverse_reverse] at k
      exact (k sx sy e).symm
    rcases h.next_old.mp n with w|o
    · exact .inr (h.left_dart (h.flip.next.mpr (.inr w)))
    · exact .inl (h.right_dart (h.next.mpr (.inr o)))
  · rintro (u|u)
    · exact h.lift u
    have k := h.flip.lift (x := x) (y := y)
    rw [region_reverse] at k
    exact (k u).rotate arc_rotation.symm

variable {F K : Set (List V)}

omit [Finite V] in
lemma different (p : Patch G (region G S P O) (P ++ O) F)
    (q : Patch G (region G S P W) (P.reverse ++ W) K) :
    Disjoint (darts F) (darts K) :=
  Set.disjoint_left.mpr fun e u v => h.distinct ((p.uses e.1 e.2).mp u) ((q.uses _ _).mp v)

lemma share (p : Patch G (region G S P O) (P ++ O) F)
    (q : Patch G (region G S P W) (P.reverse ++ W) K) : Share F K := by
  intro x y z u v
  have sx : x ∈ region G S P O :=
    u.elim (fun e => ((p.uses x y).mp e).1) (fun e => ((p.uses y x).mp e).2.1)
  have tx : x ∈ region G S P W :=
    v.elim (fun e => ((q.uses x z).mp e).1) (fun e => ((q.uses z x).mp e).2.1)
  have xp : x ∈ nodes P := by rw [← h.inter]; exact ⟨sx,tx⟩
  obtain ⟨w,r|r⟩ := h.chord.toLine.incident h.ne xp
  · exact ⟨w,.inl ((p.uses _ _).mpr (h.right_dart (h.next.mpr (.inl r)))),
      .inr ((q.uses _ _).mpr (h.left_dart (h.flip.next.mpr (.inl r.reverse))))⟩
  · exact ⟨w,.inr ((p.uses _ _).mpr (h.right_dart (h.next.mpr (.inl r)))),
      .inl ((q.uses _ _).mpr (h.left_dart (h.flip.next.mpr (.inl r.reverse))))⟩

#print axioms right_dart
#print axioms left_dart
#print axioms descend
#print axioms arrows
#print axioms different
#print axioms share
end GNRS.Disc.Slice
