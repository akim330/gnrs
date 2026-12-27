import Proofs.Combinatorics.GNRSChordTwistFlip
import Proofs.Combinatorics.GNRSChordOrdinary
import Proofs.Combinatorics.GNRSChordRank

/-!
# From twisted leap families to an ordered leap

First enumerate an ordinary leap after the bank flip, with the same
two cuts. Pull all endpoints, including both ends of every jump, back
by the inverse permutation. The ordinary comparison at a second-bank
site reverses exactly once. Thus the open segment test is unchanged
at every rung, so the separation distances and the major endpoint
choices are preserved.
-/

namespace GNRS.Chord
open Bend

variable {n w k l : ℕ} {M P Q : Family n} {o : Fin n} {σ : Equiv.Perm (Fin n)}

namespace Flip

/-- Pull a two-element chord back to the original family. Injectivity
of the map on finite subsets also handles any unselected chords. -/
private lemma pull_chord {a b : Fin n}
    (h : ({a,b} : Bend.Chord n) ∈ M.image fun p => p.image σ) :
    ({σ.symm a,σ.symm b} : Bend.Chord n) ∈ M := by
  obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp h
  have e : ({σ.symm a,σ.symm b} : Bend.Chord n) = p := by
    apply Finset.image_injective σ.injective
    rw [eq]
    simp
  exact e.symm ▸ hp

variable (R : Rungs (M.image fun p => p.image σ) o false w) (F : BankFlip o R.cut σ)

/-- Reverse the second bank on the original rim. In physical clockwise
coordinates its rung endpoints now increase with the first bank. -/
def pull : Rungs M o true w where
  cut := R.cut
  x := σ.symm ∘ R.x
  y := σ.symm ∘ R.y
  chord i := pull_chord (R.chord i)
  left i := by
    rw [Function.comp_apply, fixed F (R.left i)]
    exact R.left i
  right i := stays F (R.right i)
  first := by
    intro i j h
    simp only [Function.comp_apply,fixed F (R.left i),fixed F (R.left j)]
    exact R.first h
  second := by
    intro i j h
    exact (reverse F (R.right j) (R.right i)).mpr (coord_false_lt.mp (R.second h))

/-- At a first-bank site the endpoints compared stay fixed. At a
second-bank site the inverse permutation turns the reversed coordinate
comparison into the ordinary one, even when the site itself is a rung. -/
theorem inside (z : Fin n) (i : Fin w) :
    (pull R F).inside (σ.symm z) i ↔ R.inside z i := by
  rcases lt_or_ge (clock o z) (clock o R.cut) with left | right
  · have hz : clock o (σ.symm z) < clock o (pull R F).cut := by
      rw [fixed F left]
      exact left
    rw [(pull R F).inside_left hz, R.inside_left left]
    change clock o (σ.symm (R.x i)) < clock o (σ.symm z) ↔ _
    rw [fixed F (R.left i),fixed F left]
  · rw [(pull R F).inside_right (stays F right),R.inside_right right,coord_false_lt]
    exact reverse F right (R.right i)

/-- Count exactly the same separating rungs before and after pulling
back. In particular a pair at distance zero stays at distance zero. -/
theorem distance (a b : Fin n) :
    (pull R F).distance (σ.symm a) (σ.symm b) = R.distance a b := by
  unfold Rungs.distance
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,inside R F]

lemma free {a : Fin n} (h : R.free a) : (pull R F).free (σ.symm a) :=
  fun i => ⟨σ.symm.injective.ne (h i).1,σ.symm.injective.ne (h i).2⟩

/-- Keep precisely the given major endpoints. The ordinary leap
provides both lower bounds with the original parameters. -/
def jumps (J : Jumps R k l) : Jumps (pull R F) k l where
  s := σ.symm ∘ J.s
  t := σ.symm ∘ J.t
  chord i := pull_chord (J.chord i)
  injS := σ.symm.injective.comp J.injS
  injT := σ.symm.injective.comp J.injT
  apart i j := σ.symm.injective.ne (J.apart i j)
  freeS i := free R F (J.freeS i)
  freeT i := free R F (J.freeT i)
  jump i := (J.jump i).trans_eq (distance R F _ _).symm
  separate i j ne := (J.separate i j ne).trans_eq (distance R F _ _).symm

#print axioms pull_chord
#print axioms pull
#print axioms inside
#print axioms distance
#print axioms free
#print axioms jumps

end Flip

/-- Convert a twisted leap on two specified subfamilies to the
ordered form in the ambient family, for the same size and distance. -/
theorem of_twisted (hp : P ⊆ M) (hq : Q ⊆ M) (leap : Bend.TwistedLeap P Q k l) :
    GNRS.Chord.Leap M true k l := by
  obtain ⟨o,c,σ,banks,flip,ordinary⟩ := leap
  obtain ⟨w,R,cut,⟨J⟩⟩ := of_banks (M := M.image fun p => p.image σ)
    (Finset.image_subset_image hp) (Finset.image_subset_image hq) ordinary (Flip.banks flip banks)
  have F : BankFlip o R.cut σ := cut.symm ▸ flip
  exact ⟨o,w,Flip.pull R F,⟨Flip.jumps R F J⟩⟩

#print axioms of_twisted
end GNRS.Chord
