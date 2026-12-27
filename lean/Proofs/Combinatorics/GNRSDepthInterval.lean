import Proofs.Combinatorics.GNRSDepthAlong

/-!
# Replacing an open interval of a boundary

The old hole travels from a through U to c and through O back
to a. The incoming disk travels backwards on P, then through U.
The resulting hole follows P and the unchanged opposite arc O.
The proof records the common sides and both directions of the
boundary update.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc List
variable {L M N A B C D U O : List V} {x y a b c r : V}

variable {P : List V}


/-- The path with the specified endpoints and interior listing. -/
def segment (a : V) (U : List V) (c : V) := a :: (U ++ [c])

theorem segment_length : 2 ≤ (segment a U c).length := by simp [segment]

theorem Along.middle (h : Along (segment a U c) x y) (ne : U ≠ []) :
    x ∈ U ∨ y ∈ U := h.elim (fun e => e.middle ne) (fun e => (e.middle ne).symm)

theorem Along.apart (nd : (P ++ U).Nodup) (ne : U ≠ []) (g : Along P x y)
    (l : Along (segment a U c) x y) : False := by
  have sep := (List.nodup_append'.mp nd).2.2
  exact (l.middle ne).elim (sep g.left) (sep g.right)

theorem border_split (nd : (P ++ O).Nodup) (first : ∃ T, P = a :: T)
    (last : ∃ T, P = T ++ [c]) (ne : a ≠ c) :
    Border (P ++ O) x y ↔ Along P x y ∨ Along (segment c O a) x y := by
  rw [Border,next_split nd first last ne,next_split nd first last ne,Along,Along,segment]
  tauto

/-- Combinatorial data of an ear or a genus-preserving layer. -/
structure Interval (L P U O : List V) (a c : V) : Prop where
  nd : L.Nodup
  order : L ~r (a :: (U ++ c :: O))
  first : ∃ T, P = a :: T
  last : ∃ T, P = T ++ [c]
  occupied : U ≠ []
  retained : O ≠ []
  incoming : (P.reverse ++ U).Nodup
  result : (P ++ O).Nodup

namespace Interval
variable (h : Interval L P U O a c)
include h

theorem neat : (segment a U c ++ O).Nodup := by
  simpa [segment] using h.order.nodup_iff.mp h.nd

theorem simple : (segment a U c).Nodup := (List.nodup_append'.mp h.neat).1

theorem ne : a ≠ c := fun e => (List.nodup_cons.mp h.simple).1 (by simp [e])

theorem old : Border L x y ↔ Along (segment a U c) x y ∨ Along (segment c O a) x y := by
  have rot : L ~r (segment a U c ++ O) := by simpa [segment] using h.order
  have forward : Border L x y ↔ Border (segment a U c ++ O) x y :=
    ⟨fun e => e.imp (fun k => k.rotate rot) (fun k => k.rotate rot),
      fun e => e.imp (fun k => k.rotate rot.symm) (fun k => k.rotate rot.symm)⟩
  exact forward.trans (border_split h.neat ⟨_,rfl⟩ ⟨a :: U,rfl⟩ h.ne)

theorem added : Border (P.reverse ++ U) x y ↔ Along P x y ∨ Along (segment a U c) x y := by
  obtain ⟨s,hs⟩ := h.first
  obtain ⟨t,ht⟩ := h.last
  have first : ∃ T, P.reverse = c :: T := ⟨t.reverse,by rw [ht]; simp⟩
  have last : ∃ T, P.reverse = T ++ [a] := ⟨s.reverse,by rw [hs,List.reverse_cons]⟩
  rw [border_split h.incoming first last h.ne.symm,Along.reverse_iff]

theorem new : Border (P ++ O) x y ↔ Along P x y ∨ Along (segment c O a) x y :=
  border_split h.result h.first h.last h.ne

theorem shared : Border L x y ∧ Border (P.reverse ++ U) x y ↔ Along (segment a U c) x y := by
  rw [h.old,h.added]
  have : ¬ (Along P x y ∧ Along (segment c O a) x y) :=
    fun e => Along.apart h.result h.retained e.1 e.2
  refine ⟨?_,fun g => ⟨.inl g,.inr g⟩⟩
  rintro ⟨g,k⟩
  exact g.elim id (fun e => k.resolve_left (fun p => this ⟨p,e⟩))

theorem update : Border (P ++ O) x y ↔
    (Border L x y ∧ ¬Border (P.reverse ++ U) x y) ∨
    (Border (P.reverse ++ U) x y ∧ ¬Border L x y) := by
  rw [h.new,h.old,h.added]
  have a₁ : ¬ (Along P x y ∧ Along (segment c O a) x y) :=
    fun e => Along.apart h.result h.retained e.1 e.2
  have a₂ : ¬ (Along (segment a U c) x y ∧ Along (segment c O a) x y) :=
    fun e => Along.apart h.neat h.retained e.1 e.2
  have a₃ : ¬ (Along P x y ∧ Along (segment a U c) x y) :=
    fun e => Along.apart h.incoming h.occupied e.1.reverse e.2
  tauto

#print axioms segment
#print axioms segment_length
#print axioms Along.middle
#print axioms Along.apart
#print axioms border_split
#print axioms Interval
#print axioms neat
#print axioms simple
#print axioms ne
#print axioms old
#print axioms added
#print axioms new
#print axioms shared
#print axioms update

end Interval
end GNRS.Depth
