import Proofs.Combinatorics.GNRSStripContact

/-!
# Prescribing the outer portion of an attachment path

At the last step on row t, continue outward along the selected
radial column. Its entire remaining list lies on the open side.
Thus it has no repeated vertex with the prefix and may be kept
literally as the path suffix.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p w h k} {m : Marks M R} {W : Blocks w q}
    {i j l : Fin q} {A B : List V} {x y : V} {e rev : Bool} {o : Fin n}
    {f : Fin w → Fin n}


namespace Survey
variable (s : Survey U S K a c) (lo : a < t) (hi : t < c)
include lo hi

omit lo in
lemma stem_leg (j : Fin n) : nodes (U.stem t c j) ⊆ nodes (U.leg t c j) := by
  have eq : U.leg t c j = U.run t j ++ U.stem t c j := by
    rw [U.leg_at le_rfl hi]
    simp [Channel.stem,Channel.track]
  rw [eq]
  exact fun _ h => List.mem_append_right _ h

lemma stem (j : Fin n) : nodes (U.stem t c j) ⊆ s.openSide t := by
  have free := U.stem_clear hi s.size j
  have path := U.stem_line hi s.size j
  have ne : U.start t j ≠ U.stop (c-1) j := by
    intro eq
    exact Set.disjoint_left.mp (U.apart t (hi.le.trans s.size) _ s.size hi.ne)
      ((U.wheel t).sub _ (U.first _ (hi.trans_le s.size) _))
      (eq.symm ▸ U.stop_rim (by omega) s.size j)
  have last := (List.mem_cons.mp path.finish).resolve_left ne.symm
  have conn := chain_connected path.chain.tail (List.ne_nil_of_mem last)
  have open' := s.side lo.le hi le_rfl (U.stop_rim (by omega) s.size j)
  have sub := ((stem_leg hi j).trans
    (U.leg_band (by omega) hi.le s.size _)).trans (s.used lo.le hi.le)
  intro x m
  apply propagate conn last open' _ m
  intro z h y g e a
  exact (s.step _ lo.le hi a (sub h) (sub g) e).2.resolve_right (Set.disjoint_left.mp free g)

end Survey
namespace Approach
variable (u : Approach s m e o f rev B) (lo : a < t) (hi : t < c)
include u lo hi

lemma usable {j : Fin w} (b : Buffered W i j) :
    nodes (U.leg t c (f j)) ⊆ M.room W Z i :=
  fun _ v => .inr ⟨M.inside j.isLt (u.here lo hi _ v),b.whole M (u.here lo hi _ v)⟩

lemma along {j : Fin w} (b : Buffered W i j) (on : y ∈ (U.wheel t).rim)
    (leg : y ∈ U.leg t c (f j)) :
    Via G (M.room W Z i \ s.openSide t) y (U.start t (f j)) := by
  have at' := U.run_line (r := t) (by omega) (hi.trans_le s.size) (f j)
  have m : y ∈ nodes (U.run t (f j)) := by
    rw [← s.foot lo hi]
    exact ⟨leg,on⟩
  apply Via.along at'.conn _ m at'.finish
  rw [← s.foot lo hi]
  exact fun _ v => ⟨u.usable lo hi b v.1,Set.disjoint_right.mp
    (s.earlier t lo.le hi _ le_rfl) v.2⟩

/-- Every wheel contact of the completed path is its pin. -/
lemma terminal {j : Fin w} {C : List V} (path : nodes C ⊆ (s.openSide t)ᶜ)
    (only : nodes (U.wheel c).rim = R) :
    ∀ v ∈ C ++ U.stem t c (f j), v ∈ R → v = m.pin e j.val := by
  intro v mem h
  rw [← only] at h
  rw [u.pin]
  rcases List.mem_append.mp mem with b|b
  · exact (path b (s.side lo.le hi le_rfl h)).elim
  exact U.leg_pin (by omega) s.size _ _ (Survey.stem_leg hi _ b) h

end Approach
#print axioms Survey.stem_leg
#print axioms Survey.stem
#print axioms Approach.usable
#print axioms Approach.along
#print axioms Approach.terminal
end GNRS.Strip
