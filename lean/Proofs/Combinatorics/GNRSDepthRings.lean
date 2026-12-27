import Proofs.Combinatorics.GNRSDepthSphere

/-!
# Marking the prescribed orders of several perimeters

A cellular tiling of the auxiliary graph has two choices of flag
on each spoke. A common tile on every consecutive pair of spokes
witnesses the old order for either choice. This argument works for
twisted gluings, arbitrary genus and an arbitrary number of poles.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {g p m : ℕ} {J : Type*}


/-- The base and its ordered perimeters, before supplying its
particular embedding. -/
structure Rings (V : Type u) where
  F : SimpleGraph V
  Y : Set V
  T : Set V
  inside : T ⊆ Y
  q : ℕ
  π : T → Fin q
  n : Fin q → ℕ
  positive : ∀ i, 0 < n i
  site : ∀ i, Fin (n i) → T
  owner : ∀ i j, π (site i j) = i
  exactSite : ∀ t, ∃! j, site (π t) j = t
  connected : (auxiliary F Y T π).Connected

namespace Rings
variable (R : Rings V)

def graph := auxiliary R.F R.Y R.T R.π

def base (t : R.T) : R.Y ⊕ Fin R.q := .inl ⟨t,R.inside t.property⟩

theorem edge (t : R.T) : R.graph.Adj (.inr (R.π t)) (R.base t) := ⟨t.property,rfl⟩

theorem base_inj : Function.Injective R.base :=
  fun _ _ h => Subtype.ext (congrArg (fun x : R.Y => x.val) (Sum.inl.inj h))

theorem site_inj (i : Fin R.q) : Function.Injective (R.site i) := by
  intro b c e
  have q := R.exactSite (R.site i c)
  rw [R.owner] at q
  exact q.unique e rfl

variable (T : Tiles R.graph J)

/-- One old corner is prescribed for each linear successor.
The wraparound corner is not required. -/
def Aligned : Prop := ∀ i (b c : Fin (R.n i)), b.val + 1 = c.val →
  ∃ j, T.side j (.inr i) (R.base (R.site i b)) ∧ T.side j (.inr i) (R.base (R.site i c))

variable [Finite V] [Finite J]

def mark (t : R.T) := ((T.drawing T.labels).onto _ _ (R.edge t)).choose

theorem pole (t : R.T) : (T.drawing T.labels).tail (R.mark T t) = .inr (R.π t) :=
  ((T.drawing T.labels).onto _ _ (R.edge t)).choose_spec.1

theorem spoke (t : R.T) :
    (T.drawing T.labels).tail ((T.drawing T.labels).a (R.mark T t)) = R.base t :=
  ((T.drawing T.labels).onto _ _ (R.edge t)).choose_spec.2

theorem follow (h : R.Aligned T) (i : Fin R.q) (b c : Fin (R.n i))
    (e : b.val + 1 = c.val) :
    ((T.drawing T.labels).old (R.mark T)).Adj (R.site i b) (R.site i c) := by
  obtain ⟨j,hb,hc⟩ := h i b c e
  have diff := (R.site_inj i).ne (show b ≠ c by intro eq; subst c; omega)
  refine ⟨diff,T.angle T.labels hb hc (R.base_inj.ne diff) _ _ ?_ (R.spoke T _) ?_ (R.spoke T _)⟩
  · rw [R.pole,R.owner]
  · rw [R.pole,R.owner]

/-- Supply the exact auxiliary map and the finite flag names expected
by a bounded-depth cellular patch. -/
def cap (h : R.Aligned T) (poles : R.q ≤ max 1 p) (le : m ≤ g)
    (euler : Nat.card (R.Y ⊕ Fin R.q) + Nat.card J + m = R.graph.edgeSet.ncard + 2) :
    Cap V g p where
  F := R.F
  Y := R.Y
  T := R.T
  inside := R.inside
  q := R.q
  poles := poles
  π := R.π
  n := R.n
  positive := R.positive
  site := R.site
  owner := R.owner
  exactSite := R.exactSite
  connected := R.connected
  r := Nat.card T.Flag
  D := T.drawing T.labels
  genus := m
  genus_le := le
  euler := T.euler_eq T.labels euler
  flag := R.mark T
  pole := R.pole T
  base := R.spoke T
  follow := R.follow T h

#print axioms Rings
#print axioms graph
#print axioms base
#print axioms edge
#print axioms base_inj
#print axioms site_inj
#print axioms Aligned
#print axioms mark
#print axioms pole
#print axioms spoke
#print axioms follow
#print axioms cap

end Rings
end GNRS.Depth
