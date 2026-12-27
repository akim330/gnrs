import Proofs.Combinatorics.GNRSCylinderColumn
import Proofs.Combinatorics.GNRSChannelAnnulusAlong

/-!
# A prescribed list along one channel column

Traverse exactly the interval between the incoming and outgoing
gate on each wheel and keep the whole intervening radial path.
Using half-open lists makes the order independent of where a
column is split.
-/

noncomputable section
namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List

variable {V : Type*} {G : SimpleGraph V} {n d a b r : ℕ} (U : Channel G n d)

/-- Select using only the list and the two endpoints. Thus changing
the ambient graph cannot affect the selected list. -/
private def slice (P : List V) (x y : V) : List V := by
  classical
  exact if h : ∃ Q, (∃ L, Q = x :: L) ∧ (∃ L, Q = L ++ [y]) ∧
    (Q <:+: P ∨ Q.reverse <:+: P) then h.choose else []

private theorem slice_ok {P : List V} {x y : V} (h : P.IsChain G.Adj) (n : P.Nodup)
    (hx : x ∈ P) (hy : y ∈ P) :
    Line G x y (slice P x y) ∧ (slice P x y <:+: P ∨ (slice P x y).reverse <:+: P) := by
  obtain ⟨Q,q,t⟩ := Disc.interval h n hx hy
  have ex : ∃ B, (∃ L, B = x :: L) ∧ (∃ L, B = L ++ [y]) ∧
      (B <:+: P ∨ B.reverse <:+: P) := ⟨Q,q.first,q.last,t⟩
  rw [slice,dite_eq_left ex]
  have sub {B : List V} (u : B <:+: P) : B.IsChain G.Adj ∧ B.Nodup := by
    obtain ⟨L,R,rfl⟩ := u
    exact ⟨h.left_of_append.right_of_append,(List.nodup_append'.mp (List.nodup_append'.mp n).1).2.1⟩
  obtain ⟨first,last,part⟩ := ex.choose_spec
  suffices ok : ex.choose.IsChain G.Adj ∧ ex.choose.Nodup from ⟨⟨first,last,ok.1,ok.2⟩,part⟩
  rcases part with l|l
  · exact sub l
  exact ⟨(List.isChain_reverse.mp (sub l).1).imp fun _ _ e => e.symm,
    List.nodup_reverse.mp (sub l).2⟩

/-- The part of row r traversed in column i. -/
def run (r : ℕ) (i : Fin n) :=
  slice ((U.wheel r).block i) (U.stop (r-1) i) (U.start r i)

theorem run_line (hr : 1 ≤ r) (rd : r < d) (i : Fin n) :
    Line G (U.stop (r-1) i) (U.start r i) (U.run r i) :=
  (slice_ok ((U.wheel r).line i).chain ((U.wheel r).line i).nd
    (U.stop_block hr rd.le i) (U.first r rd i)).1

theorem run_block (hr : 1 ≤ r) (rd : r < d) (i : Fin n) :
    U.run r i <:+: (U.wheel r).block i ∨ (U.run r i).reverse <:+: (U.wheel r).block i :=
  (slice_ok ((U.wheel r).line i).chain ((U.wheel r).line i).nd
    (U.stop_block hr rd.le i) (U.first r rd i)).2

theorem run_sub (hr : 1 ≤ r) (rd : r < d) (i : Fin n) :
    nodes (U.run r i) ⊆ nodes ((U.wheel r).block i) := by
  intro z hz
  rcases U.run_block hr rd i with h|h
  · exact h.sublist.subset hz
  exact h.sublist.subset (List.mem_reverse.mpr hz)

/-- The track from row a to just before the gate at row b. -/
def track (a b : ℕ) (i : Fin n) :=
  (List.range' a (b-a)).flatMap fun r => U.run r i ++ U.mid r i

/-- The corresponding list including the final gate. -/
def leg (a b : ℕ) (i : Fin n) := U.track a b i ++ [U.stop (b-1) i]

theorem track_split (ar : a ≤ r) (rb : r ≤ b) (i : Fin n) :
    U.track a b i = U.track a r i ++ U.track r b i := by
  have eq := List.range'_append_1 (s := a) (m := r-a) (n := b-r)
  rw [show a+(r-a) = r by omega,show r-a+(b-r) = b-a by omega] at eq
  rw [track,← eq,List.flatMap_append]
  rfl

theorem track_first (ab : a < b) (i : Fin n) :
    U.track a b i = (U.run a i ++ U.mid a i) ++ U.track (a+1) b i := by
  rw [U.track_split (show a ≤ a+1 by omega) ab]
  simp [track,List.range'_succ]

theorem leg_split (ar : a ≤ r) (rb : r ≤ b) (i : Fin n) :
    U.leg a b i = U.track a r i ++ U.leg r b i := by
  rw [leg,U.track_split ar rb,List.append_assoc]
  rfl

theorem leg_at (ar : a ≤ r) (rb : r < b) (i : Fin n) :
    U.leg a b i = U.track a r i ++ U.run r i ++ U.mid r i ++ U.leg (r+1) b i := by
  rw [U.leg_split ar rb.le,leg,U.track_first rb]
  simp [leg]

theorem track_sub (ha : 1 ≤ a) (bd : b ≤ d) (i : Fin n) :
    nodes (U.track a b i) ⊆ U.column a b i := by
  intro z hz
  obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp hz
  obtain ⟨s,lt,e⟩ := List.mem_range'.mp hr
  rw [one_mul] at e
  refine ⟨r,by omega,by omega,?_⟩
  exact (List.mem_append.mp m).imp_left fun h => U.run_sub (by omega) (by omega) i h

theorem leg_sub (ha : 1 ≤ a) (bd : b ≤ d) (i : Fin n) :
    nodes (U.leg a b i) ⊆ U.privatePath a b i := by
  intro z hz
  rcases List.mem_append.mp hz with h|e
  · exact .inr (U.track_sub ha bd i h)
  exact .inl (List.mem_singleton.mp e)

#print axioms run_line
#print axioms run_block
#print axioms run_sub
#print axioms track_split
#print axioms track_first
#print axioms leg_split
#print axioms leg_at
#print axioms track_sub
#print axioms leg_sub

end GNRS.Flat.Channel
