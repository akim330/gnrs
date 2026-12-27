import Mathlib.Data.Nat.Dist
import Proofs.Combinatorics.GNRSBendBank

/-!
# Leap patterns on an annulus

Endpoint form of Kawarabayashi, Thomas and Wollan, arXiv:2010.12397,
Definitions 6.1, 6.2 and 8.4. The first bank starts at an arbitrary
cut `o` and the second at `cut`. In the twisted case the second bank
is the flipped segment. All sites on it change order together,
including the endpoints of the extra chords.

The base transaction is listed in order on its first bank. The
second ends come in reverse order after the possible flip, exactly
the noncrossing condition. Only the specified chords are used.
The host may have additional contacts.
-/

noncomputable section
namespace GNRS.Chord
open SimpleGraph Bend
open scoped Classical
universe u
variable {n w k l : ℕ} {M : Family n} {o : Fin n} {f : Bool}

/-- The base paths, called rungs. With `f = false` they are nested
in the original order. With `f = true` they are nested after flipping
the second bank. The two cut positions need not be marked. -/
structure Rungs (M : Family n) (o : Fin n) (f : Bool) (w : ℕ) where
  cut : Fin n
  x : Fin w → Fin n
  y : Fin w → Fin n
  chord : ∀ i, ({x i,y i} : Bend.Chord n) ∈ M
  left : ∀ i, clock o (x i) < clock o cut
  right : ∀ i, clock o cut ≤ clock o (y i)
  first : StrictMono (clock o ∘ x)
  second : StrictMono (coord o f ∘ y)

namespace Rungs
variable (R : Rungs M o f w)

/-- Read the first bank clockwise, followed by the second bank in
the order specified by the leap definition. The offset separates
the two coordinate ranges even for a cut that wraps past zero. -/
def position (z : Fin n) : ℕ :=
  if clock o z < clock o R.cut then clock o z else 2*n + coord o (!f) z

/-- The open segment between the ends of rung `i` in this order. -/
def inside (z : Fin n) (i : Fin w) : Prop :=
  R.position (R.x i) < R.position z ∧ R.position z < R.position (R.y i)

/-- KTW's separation distance. A rung separates the two sites
exactly when just one lies in its open segment. The sites used
below are disjoint from all rung endpoints. -/
def distance (a b : Fin n) : ℕ :=
  (Finset.univ.filter fun i => ¬ (R.inside a i ↔ R.inside b i)).card

/-- An extra endpoint is not allowed to be a rung endpoint. -/
def free (z : Fin n) : Prop := ∀ i, z ≠ R.x i ∧ z ≠ R.y i

end Rungs

/-- The additional linkage has exactly `k` chords with distinct
endpoints. Only the designated ends `t` have to be far from one
another. A jump may have both its ends on the same bank. -/
structure Jumps (R : Rungs M o f w) (k l : ℕ) where
  s : Fin k → Fin n
  t : Fin k → Fin n
  chord : ∀ i, ({s i,t i} : Bend.Chord n) ∈ M
  injS : Function.Injective s
  injT : Function.Injective t
  apart : ∀ i j, s i ≠ t j
  freeS : ∀ i, R.free (s i)
  freeT : ∀ i, R.free (t i)
  jump : ∀ i, l ≤ R.distance (s i) (t i)
  separate : ∀ i j, i ≠ j → l ≤ R.distance (t i) (t j)

/-- A leap (`false`) or twisted leap (`true`) occurring among the
chords of the annulus, with unrestricted starting cut and base size. -/
def Leap (M : Family n) (twisted : Bool) (k l : ℕ) : Prop :=
  ∃ (o : Fin n) (w : ℕ) (R : Rungs M o twisted w), Nonempty (Jumps R k l)

/-- The qualitative clique obstruction. All three thresholds depend
only on the clique order. They apply to both orientations, all larger
parameters and every annulus with the indicated rim contacts. -/
def LeapObstruction : Prop :=
  ∀ t : ℕ, ∃ h₀ k₀ l₀ : ℕ, 0 < h₀ ∧ 0 < k₀ ∧ 0 < l₀ ∧
    ∀ {V : Type u} {G : SimpleGraph V} {n h k l : ℕ} {M : Family n} {twisted : Bool},
      h₀ ≤ h → k₀ ≤ k → l₀ ≤ l → Annulus G M h → Leap M twisted k l →
        Problem.Minor (⊤ : SimpleGraph (Fin t)) G

#print axioms Rungs
#print axioms Rungs.position
#print axioms Rungs.inside
#print axioms Rungs.distance
#print axioms Rungs.free
#print axioms Jumps
#print axioms Leap
#print axioms LeapObstruction
end GNRS.Chord
end

noncomputable section
namespace GNRS.Bend
open scoped Classical
variable {n : ℕ}

/-- A chord has its ends on opposite open arcs cut out by `x,y`. -/
def Separates (p : Chord n) (x y : Fin n) : Prop :=
  ∃ a ∈ p, ∃ b ∈ p, Between x a y ∧ Between y b x

/-- Definition 6.1 of KTW. This counts separating members of the
base family. The leap hypotheses use it only away from its ends. -/
def leapDistance (P : Family n) (x y : Fin n) : ℕ :=
  (P.filter fun p => Separates p x y).card

/-- Ordinary (k,l)-leap on the two specified families, in the
convention of KTW Definition 6.2. Unused ports can occur anywhere.
The major endpoint function matters only on members of `Q`. -/
structure Leap (P Q : Family n) (k l : ℕ) : Prop where
  matching : Matching (P ∪ Q)
  disjoint : Disjoint P Q
  transaction : Transaction P
  planar : Planar P
  card : Q.card = k
  long : ∀ q ∈ Q, ∀ x ∈ q, ∀ y ∈ q, x ≠ y → l ≤ leapDistance P x y
  major : ∃ t : Chord n → Fin n, (∀ q ∈ Q, t q ∈ q) ∧
    ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → l ≤ leapDistance P (t q) (t r)

/-- Flip the second segment of the circular order. Every port in
the first segment stays put and the other segment is reversed. -/
structure BankFlip (o c : Fin n) (σ : Equiv.Perm (Fin n)) : Prop where
  fixed : ∀ x, clock o x < clock o c → σ x = x
  stays : ∀ x, clock o c ≤ clock o x → clock o c ≤ clock o (σ x)
  reverse : ∀ x y, clock o c ≤ clock o x → clock o x < clock o y →
    clock o (σ y) < clock o (σ x)

/-- KTW Definition 8.4. The flipped segment starts at `c` and ends
just before `o`. Both families are transported by the same flip. -/
def TwistedLeap (P Q : Family n) (k l : ℕ) : Prop :=
  ∃ (o c : Fin n) (σ : Equiv.Perm (Fin n)), Banks P o c ∧ BankFlip o c σ ∧
    Leap (P.image fun p => p.image σ) (Q.image fun q => q.image σ) k l

#print axioms Separates
#print axioms leapDistance
#print axioms Leap
#print axioms BankFlip
#print axioms TwistedLeap
end GNRS.Bend
end

namespace GNRS.Chord
open SimpleGraph Bend
universe u

/-- Shared form for two explicit subfamilies on the same rim.
The thresholds are uniform over finite hosts and unused ports. -/
def FamilyObstruction : Prop :=
  ∀ t : ℕ, ∃ h₀ k₀ l₀ : ℕ, 0 < h₀ ∧ 0 < k₀ ∧ 0 < l₀ ∧
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {n h k l : ℕ} {M P Q : Family n},
      h₀ ≤ h → k₀ ≤ k → l₀ ≤ l → Annulus G M h → P ⊆ M → Q ⊆ M →
        (Bend.Leap P Q k l ∨ TwistedLeap P Q k l) → Problem.Minor (⊤ : SimpleGraph (Fin t)) G

#print axioms FamilyObstruction
end GNRS.Chord
