import Proofs.Combinatorics.GNRSChordChoice
import Proofs.Combinatorics.GNRSChordPacking
import Proofs.Combinatorics.GNRSChordTwist

/-!
# A sufficiently large leap forces a clique minor

The annulus version of the leap implication of Kawarabayashi,
Thomas and Wollan, arXiv:2010.12397, §8. The same thresholds work
with or without the twist. We ask only for an ordinary minor,
with no requirement on the wall vertices in the branch sets.

The rank gap needed in each four-rung block is two. Separation
eight allows one to select these sites, or to pair jumps through
a crowded remote interval. In particular the required separation
does not grow with the order of the clique.
-/

namespace GNRS.Chord
open SimpleGraph Bend Finset
universe u

variable {n h w k l q t : ℕ} {V : Type u} {G : SimpleGraph V} {M P Q : Family n}
  {o : Fin n} {f : Bool}

/-- Number of jumps sufficient for a clique of order `t`. First
allow for pairs of remote contacts, then for the interval packing
alternative, then for extracting well-spaced ranks. -/
def jumpBound (t : ℕ) : ℕ :=
  let q := PairGrid.needed t
  choiceBound (intervalBound q (remoteBound q))

theorem jumpBound_pos (t : ℕ) : 0 < jumpBound t := by
  unfold jumpBound choiceBound
  exact Nat.succ_pos _

/-- If the unmarked ends lie in one interval, retain a common side
of it for the marked ones. The active sites are the marked ends.
The other ends need only occupy distinct ports. -/
private lemma clustered (A : Annulus G M h) (R : Rungs M o f w) (J : Jumps R k l)
    (L U : ℕ) (I : Finset (Fin k)) (hq : 0 < q) (large : 2*remoteBound q ≤ I.card)
    (cluster : ∀ i ∈ I, L ≤ R.rank (J.s i) ∧ R.rank (J.s i) ≤ U ∧
      2 ≤ R.rank (J.t i) ∧ R.rank (J.t i) + 2 ≤ w ∧
      (R.rank (J.t i) + 2 ≤ L ∨ U + 2 ≤ R.rank (J.t i)))
    (gap : 8 ≤ l) (room : t+1 ≤ h) (wide : PairGrid.needed t ≤ q) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G := by
  obtain ⟨D, sub, many, side⟩ := half I (fun i => R.rank (J.t i) + 2 ≤ L) large
  refine many_remote A R D J.t J.s hq many ?_ (fun i _ => ⟨J.freeT i, J.freeS i⟩) ?_ ?_
    (fun _ _ _ _ e => J.injS e) ?_ room wide
  · intro i _
    rw [pair_comm]
    exact J.chord i
  · intro i hi
    obtain ⟨_,_,lo,hi',_⟩ := cluster i (sub hi)
    exact ⟨lo,hi'⟩
  · intro i _ j _ ne
    rw [← R.distance_eq]
    exact (show 2 ≤ l by omega).trans (J.separate i j ne)
  · rcases side with before | after
    · exact .inl fun i hi j hj => (before i hi).trans (cluster j (sub hj)).1
    · refine .inr fun i hi j hj => ?_
      have high := (cluster i (sub hi)).2.2.2.2.resolve_left (after i hi)
      exact (Nat.add_le_add_right (cluster j (sub hj)).2.1 2).trans high

/-- The indexed version, uniform in the orientation, width and
position of the cut. The host graph itself can even be infinite. -/
theorem jumps_clique (A : Annulus G M h) (R : Rungs M o f w) (J : Jumps R k l)
    (depth : t+1 ≤ h) (many : jumpBound t ≤ k) (gap : 8 ≤ l) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G := by
  let q := PairGrid.needed t
  have hq : 0 < q := by unfold q PairGrid.needed; omega
  have jump (i) : l ≤ Nat.dist (R.rank (J.s i)) (R.rank (J.t i)) := by
    rw [← R.distance_eq]
    exact J.jump i
  have separate (i j) (ne : i ≠ j) : l ≤ Nat.dist (R.rank (J.t i)) (R.rank (J.t j)) := by
    rw [← R.distance_eq]
    exact J.separate i j ne
  rcases choose_jumps (R.rank ∘ J.s) (R.rank ∘ J.t)
      (fun i => R.rank_le _) (fun i => R.rank_le _) jump separate
      (g := 2) (N := intervalBound q (remoteBound q)) (by decide) gap many with
    ⟨e,_,margin,left,right,cross⟩ | ⟨L,U,I,_,_,_,large,cluster⟩
  · exact spaced_clique A R (J.s ∘ e) (J.t ∘ e) hq le_rfl (fun i => J.chord (e i))
      (fun i => ⟨J.freeS _, J.freeT _⟩) margin left right cross depth le_rfl
  · have enough := le_intervalBound (b := remoteBound q) hq
    exact clustered A R J L U I hq (by omega) cluster gap depth le_rfl

/-- A leap specified directly among the rim contacts. -/
theorem leap_clique (A : Annulus G M h) (leap : Chord.Leap M f k l)
    (depth : t+1 ≤ h) (many : jumpBound t ≤ k) (gap : 8 ≤ l) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G := by
  obtain ⟨_,_,R,⟨J⟩⟩ := leap
  exact jumps_clique A R J depth many gap

/-- The ordinary leap implication on the two given subfamilies.
All unused ports and all other members of the ambient family are allowed. -/
theorem ordinary_clique (A : Annulus G M h) (hp : P ⊆ M) (hq : Q ⊆ M)
    (leap : Bend.Leap P Q k l) (depth : t+1 ≤ h) (many : jumpBound t ≤ k) (gap : 8 ≤ l) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G :=
  leap_clique A (of_ordinary hp hq leap) depth many gap

/-- Flip the entire specified segment to read the leap, then
produce the minor in the original annulus. -/
theorem twisted_clique (A : Annulus G M h) (hp : P ⊆ M) (hq : Q ⊆ M)
    (leap : Bend.TwistedLeap P Q k l) (depth : t+1 ≤ h) (many : jumpBound t ≤ k) (gap : 8 ≤ l) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G :=
  leap_clique A (of_twisted hp hq leap) depth many gap

/-- Both permitted orientations with the same explicit bounds. -/
theorem family_clique (A : Annulus G M h) (hp : P ⊆ M) (hq : Q ⊆ M)
    (leap : Bend.Leap P Q k l ∨ Bend.TwistedLeap P Q k l)
    (depth : t+1 ≤ h) (many : jumpBound t ≤ k) (gap : 8 ≤ l) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G :=
  leap.elim (fun ordinary => ordinary_clique A hp hq ordinary depth many gap)
    (fun twisted => twisted_clique A hp hq twisted depth many gap)

/-- The qualitative indexed target of `GNRSChordTarget`. -/
theorem leap_obstruction : LeapObstruction.{u} := by
  intro t
  refine ⟨t+1,jumpBound t,8,Nat.succ_pos _,jumpBound_pos _,by decide,?_⟩
  intro V G n h k l M f depth many gap A leap
  exact leap_clique A leap depth many gap

/-- The shared qualitative target on arbitrary finite host graphs. -/
theorem family_obstruction : FamilyObstruction.{u} := by
  intro t
  refine ⟨t+1,jumpBound t,8,Nat.succ_pos _,jumpBound_pos _,by decide,?_⟩
  intro V _ G n h k l M P Q depth many gap A hp hq leap
  exact family_clique A hp hq leap depth many gap

#print axioms jumpBound
#print axioms jumpBound_pos
#print axioms clustered
#print axioms jumps_clique
#print axioms leap_clique
#print axioms ordinary_clique
#print axioms twisted_clique
#print axioms family_clique
#print axioms leap_obstruction
#print axioms family_obstruction
end GNRS.Chord
