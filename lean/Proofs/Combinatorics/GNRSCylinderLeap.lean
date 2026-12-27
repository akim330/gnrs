import Proofs.Combinatorics.GNRSCylinderHost
import Proofs.Combinatorics.GNRSChordTheorem

/-!
# Excluding both kinds of leap on a protected disk

A leap may occupy only a subfamily of the rooted chords, and
either side may have unused gates. Realize the entire matching
before passing to the obstruction. In this way all intervening
row edges use the actual host of the society.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

namespace Oriented
open Channel
variable {U : Channel P n d} {b q : ℕ}
  {h : Halo G Z K R D₀ (U.wheel b).rim}
  (u : Nest G Z K R D₀ U) (o : Oriented U b h)
variable {l : Halo G Z K R D₀ (U.wheel a).rim}
  (v : Oriented U a l)

open Bend
variable {M A B : Family n} {E : Bend.Chord n → Set V} {k m : ℕ}

include u o v in
theorem no_leap (no : Surface.NoBiclique G Z t)
    (ha : 1 ≤ a) (gap : a+2*(t+t+1) < b) (bd : b ≤ d)
    (matchng : Matching M)
    (e : Ear.Routes h.rest (l.gated (U.stop (a-1))) (U.stop (a-1)) M E)
    (left : A ⊆ M) (right : B ⊆ M)
    (jumps : Chord.jumpBound (t+t) ≤ k) (space : 8 ≤ m) :
    ¬ (Leap A B k m ∨ TwistedLeap A B k m) := by
  obtain ⟨ann,_⟩ := o.realize u v ha gap bd matchng e
  exact fun leap => h.excludes no (Chord.family_clique ann left right leap le_rfl jumps space)

variable {c : ℕ} {l₀ : Halo G Z K R D₀ (U.wheel c).rim} (w : Oriented U c l₀)

include u o v in
lemma recover {Y : Set V} {f : Fin n → V} (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d)
    (e : Ear.Routes (h.envelope l) Y f M E) :
    Ear.Routes h.rest Y f M E := by
  refine ⟨?_,e.disjoint⟩
  intro q eq
  have r := e.route q eq
  exact ⟨r.sub,r.conn.mono (fun _ _ adj => o.envelope_sub u v ha ab bd adj),r.ends⟩

include u o v w in
theorem envelope_no_leap (no : Surface.NoBiclique G Z t)
    (hc : 1 ≤ c) (ca : c < a) (ab : a < b) (bd : b ≤ d)
    (gap : c+2*(t+t+1) < b)
    (matchng : Matching M)
    (e : Ear.Routes (h.envelope l) (l₀.gated (U.stop (c-1))) (U.stop (c-1)) M E)
    (left : A ⊆ M) (right : B ⊆ M)
    (jumps : Chord.jumpBound (t+t) ≤ k) (space : 8 ≤ m) :
    ¬ (Leap A B k m ∨ TwistedLeap A B k m) :=
  o.no_leap u w no hc gap bd matchng (o.recover u v (by omega) ab bd e) left right jumps space

#print axioms no_leap
#print axioms recover
#print axioms envelope_no_leap

end Oriented
end GNRS.Flat
