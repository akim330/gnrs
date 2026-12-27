import Proofs.Combinatorics.GNRSStripProtectedRows

/-!
# Every marked wheel contact is on an appropriate leg

On a common wheel the contact can lie on either end of the
marked bar. With distinct channels it must lie on the leg of
the current wheel, as the two radial bands are disjoint.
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


namespace Approach
variable (u : Approach s m e o f rev B)
include u

lemma bar_contact {t : ℕ} (lo : a < t) (hi : t < c)
    (j : Fin w) {v : V} (on : v ∈ (U.wheel t).rim) (cell : v ∈ M.cell j.val k) :
    v ∈ m.bar j.val := by
  rw [m.cover j.isLt] at cell
  refine cell.resolve_left fun h => Set.disjoint_left.mp (u.off lo hi) on ?_
  exact ((m.meet j.isLt) ▸ h : v ∈ M.cell j.val k ∩ R).2

omit u in
lemma tail (s : Survey U S K a c) (f : Fin w → Fin n) {t : ℕ} (lo : a < t) (hi : t < c)
    (j : Fin w) {v : V} (on : v ∈ (U.wheel t).rim) (in' : v ∈ U.leg a c (f j)) :
    v ∈ U.leg t c (f j) := by
  have h : v ∈ nodes (U.run t (f j)) := by
    rw [← U.leg_rim s.pos lo.le hi s.size]
    exact ⟨in',on⟩
  have q : v ∈ nodes (U.leg t c (f j)) ∩ nodes (U.wheel t).rim := by
    rw [s.foot lo hi]
    exact h
  exact q.1

end Approach

theorem OnWheel.receives {N : Bend.Family n} {A : Bend.Row N o w}
    {B : Bend.Chord n → Set V} {m : Marks M (nodes (U.wheel c).rim)}
    (u : OnWheel s m A B rev) : Receives s m := by
  obtain ⟨L,upper⟩ := u.joined.upper
  obtain ⟨R,lower⟩ := u.joined.lower
  intro t lo hi j v on cell
  have contact := upper.bar_contact lo hi j on cell
  have live : v ∈ U.band a (c-a) := .inl ⟨t,lo.le,by omega,on⟩
  rcases (Approach.trace_on (u.traces j)).2.2 ⟨contact,live⟩ with top|bot
  · exact ⟨_,_,_,_,_,upper,Approach.tail s A.x lo hi j on top⟩
  exact ⟨_,_,_,_,_,lower,Approach.tail s A.y lo hi j on bot⟩

theorem BetweenWheels.receives {W₀ : Fin w → Set V}
    {m : Marks M (nodes (U.wheel c).rim ∪ nodes (T.wheel c').rim)}
    (u : BetweenWheels s z m o b f g W₀ rev)
    (dis : Disjoint (U.band a (c-a)) (T.band a' (c'-a'))) : Receives s m ∧ Receives z m := by
  obtain ⟨L,upper⟩ := u.joined.upper
  obtain ⟨R,lower⟩ := u.joined.lower
  have up (i) := U.leg_band s.pos (by have := s.space; omega : a ≤ c) s.size (f i)
  have down (i) := T.leg_band z.pos (by have := z.space; omega : a' ≤ c') z.size (g i)
  constructor
  · intro t lo hi j v on cell
    have contact := upper.bar_contact lo hi j on cell
    have live : v ∈ U.band a (c-a) := .inl ⟨t,lo.le,by omega,on⟩
    have m := (Approach.trace_on (u.traces j)).2.2 ⟨contact,.inl live⟩
    exact ⟨_,_,_,_,_,upper,Approach.tail s f lo hi j on
      (m.resolve_right (fun h => Set.disjoint_left.mp dis live (down j h)))⟩
  intro t lo hi j v on cell
  have contact := lower.bar_contact lo hi j on cell
  have live : v ∈ T.band a' (c'-a') := .inl ⟨t,lo.le,by omega,on⟩
  have m := (Approach.trace_on (u.traces j)).2.2 ⟨contact,.inr live⟩
  exact ⟨_,_,_,_,_,lower,Approach.tail z g lo hi j on
    (m.resolve_left (fun h => Set.disjoint_right.mp dis live (up j h)))⟩

#print axioms Approach.bar_contact
#print axioms Approach.tail
#print axioms OnWheel.receives
#print axioms BetweenWheels.receives
end GNRS.Strip
