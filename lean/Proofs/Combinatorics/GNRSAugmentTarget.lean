import Proofs.Combinatorics.GNRSAugmentLinkage
import Proofs.Combinatorics.GNRSChordTarget
import Proofs.Combinatorics.GNRSEarRoutes

/-!
# Leap augmentation in a prescribed region

Kawarabayashi, Thomas and Wollan, arXiv:2010.12397, `secSpaths.tex`,
Lemma `augmentleap`. The ports are indexed in cyclic order. The base
chords we keep must retain their given reserves. Only the jump paths
may be rerouted. The spare is a simple path, possibly a single vertex
if the target meets the rim.
-/

namespace GNRS.Augment
open SimpleGraph
universe u

/-- Output at parameters k and l. The order of the jump family is
k − 1 throughout. We also record the bound on deleted base chords. -/
def Augmented {V : Type*} {n : ℕ} (G : SimpleGraph V) (S : Set V) (f : Fin n → V)
    (Z : Set V) (P : Bend.Family n) (U : Bend.Chord n → Set V) (k l : ℕ) : Prop :=
  ∃ P' ⊆ P, (P \ P').card ≤ (2*k - 1)*l ∧
    ∃ Q' U' W, Bend.Leap P' Q' (k - 1) l ∧ Ear.Routes G S f (P' ∪ Q') U' ∧
      (∀ p ∈ P', U' p = U p) ∧ Spare G S (Set.range f) Z W ∧
      ∀ p ∈ P' ∪ Q', Disjoint (U' p) W

/-- The finite-host interface. The linkage lives in the induced graph so
every vertex of the result stays in the prescribed region, even when
some unused ports lie outside it. -/
def LeapAugmentation : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {S Z : Set V}
    {n k l : ℕ} {f : Fin n → V} {P Q : Bend.Family n} {U : Bend.Chord n → Set V},
    1 ≤ k → 1 ≤ l → Function.Injective f → Bend.Leap P Q (k - 1) (2*k*l) →
    Ear.Routes G S f (P ∪ Q) U →
    Grid.Linkage (G.induce S) (Subtype.val ⁻¹' Set.range f) (Subtype.val ⁻¹' Z) (2*k - 1) →
    Augmented G S f Z P U k l

#print axioms Augmented
#print axioms LeapAugmentation
end GNRS.Augment
