import Proofs.Combinatorics.GNRSStripReceives

/-!
# Reaching a buffer contact within the available part of a window

A clean row leads to a marked vertex of the second buffer.
Stop the traversal as soon as a mark is encountered. All earlier
unmarked vertices stay in the window by component closure. This
ensures that the route avoids every third window as well.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p w h k} {m : Marks M R} {W : Blocks w q}
    {i j l : Fin q} {A B : List V} {x y : V} {e rev : Bool} {o : Fin n}
    {f : Fin w → Fin n}


namespace Belt

/-- For a quiet window the second buffer is retained in full. -/
abbrev room (M : Belt G S p w h k) (W : Blocks w q) (Z : Set V) (i : Fin q) :=
  available G S Z (M.layers W) i

lemma room_clear (u : M.Quiet W Z i) : Disjoint (M.room W Z i) Z := by
  apply Set.disjoint_left.mpr
  rintro x (m|m)
  · exact (inside_area m).2
  exact Set.disjoint_left.mp u.clean.clear m.2

lemma Quiet.contact {C : Set V} (u : M.Quiet W Z i) (sub : C ⊆ S \ Z)
    (c : (G.induce C).Connected) (m : x ∈ C) (start : x ∈ M.area W i Z)
    (hit : (C ∩ M.marks).Nonempty) :
    ∃ y ∈ (M.layers W).zone 2 i, Via G (C ∩ M.room W Z i) x y := by
  obtain ⟨v,h,B,b,r,l,w,z⟩ := u.on_buffer sub c m start hit
  have exits : ∀ y ∈ B, ∀ t ∈ B, y ∈ M.area W i Z → G.Adj y t →
      G.Adj y t ∧ (t ∈ M.area W i Z ∨ t ∈ M.marks) := by
    intro y _ t mt near edge
    refine ⟨edge,or_iff_not_imp_right.mpr ?_⟩
    intro fresh
    exact bank_closed near ⟨sub (b mt),fun p => (fresh p).elim⟩ edge
  rcases first_exit r l start w exits with via|⟨y,t,via⟩
  · exact ⟨v,h,via.mono fun _ u => ⟨b u.1,.inl u.2⟩⟩
  refine ⟨y,z ⟨via.finish.1,t⟩,via.mono ?_⟩
  rintro x ⟨hx,p|p⟩
  · exact ⟨b hx,.inl p⟩
  exact ⟨b hx,.inr ⟨(sub (b hx)).1,z ⟨hx,p⟩⟩⟩

end Belt

namespace Approach
variable (u : Approach s m e o f rev B) (lo : a < t) (hi : t < c)
include u lo hi

/-- For an attachment outside the chosen circuit, its first
path to the circuit stays on the inside side. -/
lemma contact (screen : M.Quiet W Z i) (free : Disjoint (nodes (U.wheel t).rim) Z)
    (paid : x ∈ Z) (outside : x ∉ s.openSide t) (meet : M.sees W Z i x) :
    ∃ y ∈ M.area W i Z, y ∈ (U.wheel t).rim ∧
      Via G (insert x (M.area W i Z) \ s.openSide t) x y := by
  let C := insert x (M.area W i Z)
  let D := (s.openSide t ∪ nodes (U.wheel t).rim)ᶜ
  have sub : C ⊆ S := by
    rintro y (rfl|u)
    · exact meet.1
    exact (Belt.inside_area u).1
  have step : ∀ a ∈ C, ∀ b ∈ C, a ∈ D → G.Adj a b →
      G.Adj a b ∧ (b ∈ D ∨ b ∈ nodes (U.wheel t).rim) := by
    intro u m v h d e
    refine ⟨e,or_iff_not_imp_right.mpr ?_⟩
    intro out p
    have open' := p.resolve_right out
    exact d (s.step _ lo.le hi open' (sub h) (sub m) e.symm).2
  obtain ⟨z,b,h⟩ := meet.2
  have c := insert_connected screen.connected b h
  have start : x ∈ D := fun m => m.elim outside (Set.disjoint_right.mp free paid)
  rcases first_exit c (.inl rfl) start (.inr (screen.pin m e)) step with via|⟨y,on,p⟩
  · apply (via.finish.2 (.inl _)).elim
    have left := W.ordered i
    have right := W.stop i
    let j : Fin w := W.center i
    change m.pin e j.val ∈ s.openSide t
    rw [u.pin]
    exact s.side lo.le hi le_rfl (U.stop_rim (by omega) s.size _)
  have mem : y ∈ M.area W i Z := p.finish.1.resolve_left
    (fun h => Set.disjoint_left.mp free on (h.symm ▸ paid))
  refine ⟨y,mem,on,p.mono ?_⟩
  rintro v ⟨hv,d|b⟩
  · exact ⟨hv,fun t => d (.inl t)⟩
  exact ⟨hv,Set.disjoint_right.mp (s.earlier t lo.le hi _ le_rfl) b⟩

#print axioms contact
end Approach
#print axioms Belt.room
#print axioms Belt.room_clear
#print axioms Belt.Quiet.contact
end GNRS.Strip
