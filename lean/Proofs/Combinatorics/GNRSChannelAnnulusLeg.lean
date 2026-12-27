import Proofs.Combinatorics.GNRSChannelAnnulusTrack

/-!
# Simplicity and order along a channel track

A completed section lies entirely off the band from the next
gate onward. Hence the half-open tracks can be joined at any
intermediate gate without introducing repetitions.
-/

noncomputable section
namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List

variable {V : Type*} {G : SimpleGraph V} {n d a b r q : ℕ} (U : Channel G n d)

/-- A column before r misses the entire band from r onward. -/
theorem column_before (hd : r+q ≤ d) (i : Fin n) :
    Disjoint (U.column a r i) (U.band r q) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨s,_,sr,m|m⟩ (⟨t,rt,td,h⟩|⟨t,rt,td,j,h⟩)
  · exact Set.disjoint_left.mp (U.apart s (by omega) t (by omega) (by omega))
      ((U.wheel s).sub _ m) h
  · exact Set.disjoint_left.mp (U.clear t (by omega) j s (by omega)) h ((U.wheel s).sub _ m)
  · exact Set.disjoint_left.mp (U.clear s (by omega) i t (by omega)) m h
  exact Set.disjoint_left.mp (U.disjoint s (by omega) t (by omega) i j (.inl (by omega))) m h

theorem private_band (ha : 1 ≤ a) (ab : a ≤ b) (bd : b ≤ d) (i : Fin n) :
    U.privatePath a b i ⊆ U.band a (b-a) := by
  rintro z (rfl|⟨r,ar,rb,m|m⟩)
  · exact .inl ⟨b,ab,by omega,U.stop_rim (by omega) bd i⟩
  · exact .inl ⟨r,ar,by omega,(U.wheel r).sub _ m⟩
  exact .inr ⟨r,ar,by omega,i,m⟩

theorem leg_band (ha : 1 ≤ a) (ab : a ≤ b) (bd : b ≤ d) (i : Fin n) :
    nodes (U.leg a b i) ⊆ U.band a (b-a) :=
  (U.leg_sub ha bd i).trans (U.private_band ha ab bd i)

/-- Traversing a single interval preserves the radial path in full. -/
theorem leg_step (hr : 1 ≤ r) (rd : r < d) (i : Fin n) :
    Line G (U.stop (r-1) i) (U.stop r i) (U.leg r (r+1) i) := by
  have e : U.leg r (r+1) i = U.run r i ++ (U.mid r i ++ [U.stop r i]) := by
    simp [leg,track,List.range'_succ]
  rw [e]
  refine (U.run_line hr rd i).extend (U.path r rd i) ?_
  intro z hz h
  have m := (U.wheel r).sub i (U.run_sub hr rd i hz)
  rcases List.mem_cons.mp h with eq|v
  · exact eq
  rcases List.mem_append.mp v with t|u
  · exact (Set.disjoint_left.mp (U.clear r rd i r rd.le) t m).elim
  obtain rfl := List.mem_singleton.mp u
  exact (Set.disjoint_left.mp (U.apart r rd.le (r+1) rd (by omega)) m
    ((U.wheel _).sub _ (U.last r rd i))).elim

/-- Simple path all the way from the first specified gate to the last. -/
theorem leg_line (ha : 1 ≤ a) (ab : a ≤ b) (bd : b ≤ d) (i : Fin n) :
    Line G (U.stop (a-1) i) (U.stop (b-1) i) (U.leg a b i) := by
  induction b,ab using Nat.le_induction with
  | base => simpa [leg,track] using Line.point G (U.stop (a-1) i)
  | succ r ar ih =>
    rw [U.leg_split ar (Nat.le_succ r)]
    refine (ih (by omega)).prepend (U.leg_step (by omega) bd i) ?_
    intro z hz m
    rcases List.mem_append.mp hz with t|u
    · exact (Set.disjoint_left.mp (U.column_before (a := a) (r := r)
        (q := r+1-r) (by omega) i) (U.track_sub ha (by omega) i t)
        (U.leg_band (by omega) (Nat.le_succ r) bd i m)).elim
    exact List.mem_singleton.mp u

/-- Both pieces retain their common gate. -/
theorem leg_parts (ha : 1 ≤ a) (ar : a ≤ r) (rb : r ≤ b) (bd : b ≤ d) (i : Fin n) :
    U.leg a r i <+: U.leg a b i ∧ U.leg r b i <:+ U.leg a b i := by
  rw [U.leg_split ar rb]
  obtain ⟨T,e⟩ := (U.leg_line (by omega) rb bd i).first
  exact ⟨⟨T,by rw [e]; simp [leg]⟩,⟨_,rfl⟩⟩

theorem leg_radial (ha : 1 ≤ a) (ar : a ≤ r) (rb : r < b) (bd : b ≤ d) (i : Fin n) :
    Depth.segment (U.start r i) (U.mid r i) (U.stop r i) <:+: U.leg a b i := by
  obtain ⟨A,e⟩ := (U.run_line (r := r) (by omega) (by omega) i).last
  obtain ⟨B,f⟩ := (U.leg_line (by omega) rb bd i).first
  refine ⟨U.track a r i ++ A,B,?_⟩
  rw [U.leg_at ar rb,e,f]
  simp [Depth.segment]

#print axioms column_before
#print axioms private_band
#print axioms leg_band
#print axioms leg_step
#print axioms leg_line
#print axioms leg_parts
#print axioms leg_radial

end GNRS.Flat.Channel
