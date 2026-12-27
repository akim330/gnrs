import Proofs.Combinatorics.GNRSWidthAverage

/-!
# Assignments returned by a prepared subtree

A stage remembers its recorded region, exposed interface and
available implications. Each slot additionally remembers the
columns which are still thresholds, including the entire exposed
interface. The target mass is the *unnormalized* value, fixed once
for the whole tree. The operations in this file initialize a bag,
restrict its interface, and refresh one slot.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width

open Assembly Finset

variable {V : Type*} {I : Type} [Fintype I] {m : V → ℝ}

/-- A random assignment satisfying the upward induction invariants.
The region and the certified pairs refer to the entire subtree.
The trace at the exposed interface is deterministic. -/
structure Stage (I : Type) [Fintype I] (V : Type*) (m : V → ℝ) where
  region : Set V
  face : Set V
  mark : I → Set V
  ref : I → Law V
  cert : Set (V × V)
  trial : Trial (I → Law V)
  inner : ∀ i, face ⊆ mark i
  outer : ∀ i, mark i ⊆ region
  cert_in : ∀ p ∈ cert, p.1 ∈ region ∧ p.2 ∈ region
  chain : ∀ j i, Chain (trial.val j i) (mark i)
  trace : ∀ j i, (trial.val j i).AgreeOn (ref i) face
  mean : ∀ x ∈ region, trial.E (fun B => total B x) = m x
  rising : ∀ x y, (x,y) ∈ cert → ∀ i, trial.All fun B => Rising (B i) x y

namespace Stage

variable {X : Set V} {x y : V} {A : I → Law V} (S : Stage I V m)

/-- Initialize one recording bag from its local scalar sweeps. -/
def start (X : Set V) (A : I → Law V) (ch : ∀ i, Chain (A i) X)
    (mass : ∀ x ∈ X, total A x = m x) : Stage I V m where
  region := X
  face := X
  mark _ := X
  ref := A
  cert := {p | p.1 ∈ X ∧ p.2 ∈ X ∧ ∀ i, Rising (A i) p.1 p.2}
  trial := Trial.fixed A
  inner _ := Set.Subset.refl _
  outer _ := Set.Subset.refl _
  cert_in _ h := ⟨h.1, h.2.1⟩
  chain _ := ch
  trace _ i := Law.AgreeOn.refl _ _
  mean x hx := by rw [Trial.fixed_E, mass x hx]
  rising _ _ h i _ := h.2.2 i

/-- Restrict the exposed interface before returning to the parent. -/
def narrow (sub : X ⊆ S.face) : Stage I V m :=
  { S with
    face := X
    inner := fun i => sub.trans (S.inner i)
    trace := fun j i => (S.trace j i).mono sub }

/-- Every vertex on the exposed interface is still a fixed column
mass at this occurrence, even immediately before retirement. -/
theorem fixed (i : I) (hx : x ∈ S.face) :
    S.trial.All fun B => (B i).oneMass x = (S.ref i).oneMass x :=
  fun j => (S.trace j i).oneMass hx

theorem center (i : I) (hx : x ∈ S.face) :
    Centered S.trial i x ((S.ref i).oneMass x) := Centered.of_fixed (S.fixed i hx)

/-- One refresh on the current station. It preserves the threshold
status of every marked column, possibly changing its endpoint. -/
def refresh (i : I) : Stage I V m where
  region := S.region
  face := S.face
  mark := S.mark
  ref := S.ref
  cert := S.cert
  trial := S.trial.bind (fresh S.face i)
  inner := S.inner
  outer := S.outer
  cert_in := S.cert_in
  chain := by
    rintro ⟨a, b⟩ j
    exact fresh_chain S.face i (S.chain a j) b
  trace := by
    rintro ⟨a, b⟩ j
    exact (fresh_trace S.face i (S.trial.val a) b j).trans (S.trace a j)
  mean x hx := ((fresh_conserves S.trial S.face i).mean x).trans (S.mean _ hx)
  rising := by
    rintro x y h j ⟨a, b⟩
    exact fresh_rising S.face i (S.rising x y h j a) b

omit [Fintype I] in
/-- The order required by the local recording bag follows directly
from a common field bound in every slot. -/
theorem initial_rising {r c : ℝ} {H : V → ℝ} {D : V → V → ℝ} {F : I → V → ℝ}
    (sweep : ∀ i, (A i).Sweep r (fun v => H v + F i v))
    (field : ∀ i, |F i x - F i y| ≤ c * D x y) (rise : c * D x y ≤ H y - H x)
    (i : I) : Rising (A i) x y := by
  intro j pos
  apply (sweep i).chain j pos x (Set.mem_univ _) y (Set.mem_univ _)
  linarith only [(abs_le.mp (field i)).2, rise]

/-- Opposite perturbations sum to zero at every recorded point. -/
theorem initial_total {r : ℝ} {H : V → ℝ} {F : I → V → ℝ}
    (sweep : ∀ i, (A i).Sweep r (fun v => H v + F i v))
    (zero : ∑ i, F i x = 0) : total A x = Fintype.card I * (r + H x) := by
  unfold total
  simp only [(sweep _).oneMass, ← add_assoc, sum_add_distrib, zero, add_zero,
    sum_const, card_univ, nsmul_eq_mul, mul_add]

#print axioms Stage
#print axioms start
#print axioms narrow
#print axioms fixed
#print axioms center
#print axioms refresh
#print axioms initial_rising
#print axioms initial_total

end Stage
end GNRS.Width
