import Proofs.Combinatorics.GNRSOpeningTrace

/-!
# The order of the gates on a cut rim

Cut the rim of a wheel at the gate of column v. Then the gates of the
other columns are met in the order of their clocks from v. The order is
kept on every part of the rim containing both gates. We also turn a
position outside a band, seen from v, into a position between the ends
of a chord of the band, seen from the second end of the chord.
-/

noncomputable section
namespace GNRS.Tiles.Reach
open SimpleGraph List Disc Flat Bend

section Lists
variable {V : Type*} {L M T : List V} {p q v : V}

/-- A part of a simple list keeps the order of any two of its entries. -/
theorem pair_restrict (nd : L.Nodup) (sub : M <+ L) (hp : p ∈ M) (hq : q ∈ M)
    (h : [p,q] <+ L) : [p,q] <+ M := by
  obtain ⟨A,B,rfl⟩ := append_of_mem hp
  have ne : p ≠ q := by simpa using h.nodup nd
  rcases mem_append.mp hq with m | m
  · -- The opposite order in M would give p, q, p in L.
    have back : [q,p] <+ L :=
      ((singleton_sublist.mpr m).append ((nil_sublist B).cons_cons p)).trans sub
    have bad := (Splitting.pair_join nd h back).nodup nd
    simp at bad
  exact sublist_append_of_sublist_right
    ((singleton_sublist.mpr ((mem_cons.mp m).resolve_left ne.symm)).cons_cons p)

/-- If v is met first, a rotation starting at v keeps the order of the rest. -/
theorem pair_tail (nd : L.Nodup) (rot : L ~r v :: T) (h : [v,p,q] <+ L) : [p,q] <+ T := by
  obtain ⟨A,B,rfl,hv,s⟩ := List.cons_sublist_iff.mp h
  obtain ⟨A₁,A₂,rfl⟩ := append_of_mem hv
  have turn : (A₁ ++ v :: A₂) ++ B ~r v :: ((A₂ ++ B) ++ A₁) := by
    simpa using List.isRotated_append (l := A₁) (l' := v :: (A₂ ++ B))
  have e := rotated_cons (turn.nodup_iff.mp nd) (turn.symm.trans rot)
  rw [← e]
  exact (s.trans (sublist_append_right ..)).trans (sublist_append_left ..)

end Lists

section Wheel
variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {T X Y : List V} {v p q i j : Fin n}
  (W : Wheel G n) {s : Fin n → V} (gate : ∀ i, s i ∈ W.block i)
include gate

theorem gate_inj (e : s p = s q) : p = q := by
  by_contra ne
  exact Set.disjoint_left.mp (W.apart p q ne) (gate p) (e ▸ gate q)

/-- The gates in clock order, on the rim cut at the gate of v. -/
theorem gate_order (rot : W.rim ~r s v :: T) (lt : clock v p < clock v q) :
    [s p,s q] <+ s v :: T := by
  have run := W.rotation v
  by_cases e : p = v
  · subst e
    have m : s q ∈ s p :: T := rot.mem_iff.mp (W.sub q (gate q))
    have ne : s q ≠ s p := fun e => lt.ne (congrArg _ (gate_inj W gate e).symm)
    exact (singleton_sublist.mpr ((mem_cons.mp m).resolve_left ne)).cons_cons _
  have first : clock v v < clock v p :=
    lt_of_le_of_ne (clock_min v p) fun h => e (clock_injective v h).symm
  have m := marks_three W v (offset_mono v first) (offset_mono v lt) (gate v) (gate p) (gate q)
  exact (pair_tail (run.nodup_iff.mp W.neat) (run.symm.trans rot) m).cons _

/-- The same on an arc which does not pass v. -/
theorem gate_arc (ij : clock v i < clock v j)
    (rot : W.rim ~r Depth.Strip.two (s i) X (s j) Y) (lt : clock v p < clock v q)
    (hp : s p ∈ Depth.segment (s i) X (s j)) (hq : s q ∈ Depth.segment (s i) X (s j)) :
    [s p,s q] <+ Depth.segment (s i) X (s j) := by
  have m := marks W v [(p,s p),(q,s q)] (by simpa using offset_mono v lt) (by simp [gate])
  have lo := offset_mono v ij
  have sub := ((W.between v lo (gate i) (gate j) rot).1.trans
    (W.run_infix v (by omega) (offset_lt v j))).sublist
  exact pair_restrict ((W.rotation v).nodup_iff.mp W.neat) sub hp hq (by simpa using m)

end Wheel

section Clocks
variable {n : ℕ} {v x y p : Fin n}

/-- Outside the interval from x to y means: strictly between y and x,
starting from y. This includes the case p = v. -/
theorem swing (xy : clock v x < clock v y) (out : clock v p < clock v x ∨ clock v y < clock v p) :
    offset y y < offset y p ∧ offset y p < offset y x := by
  unfold offset
  unfold clock at *
  split_ifs at * <;> omega

end Clocks

#print axioms pair_restrict
#print axioms pair_tail
#print axioms gate_inj
#print axioms gate_order
#print axioms gate_arc
#print axioms swing
end GNRS.Tiles.Reach
