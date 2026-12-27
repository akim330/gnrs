import Proofs.Combinatorics.GNRSLocalExterior
import Proofs.Combinatorics.GNRSLocalRows

/-!
# From the radial walk criterion to the local law

The predicate `SuffixInput` states the tight case of the precise input
in `Research/GNRSRadialInput.md` for a fixed graph and fixed constants.
It requires a *single* simultaneous law on the whole prescribed set.
The predicate is an explicit hypothesis here. The argument below uses
the changed metric and its remote connected set to obtain the law in
§8 of `Research/GNRSChangingLengths.md`.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph Problem Assembly

variable {V ι : Type*} {G : SimpleGraph V} {I : Finset ι}

/-- Condition (S) on a walk from the remote set. Quantifying over all
decompositions includes every visit when a vertex occurs more than once. -/
def Access (D : Tight G) (Z : Set V) (a θ : ℝ) (x y : V) : Prop :=
  ∃ z ∈ Z, ∃ p : G.Walk z x, ∀ {v : V} (q : G.Walk z v) (r : G.Walk v x),
    p = q.append r → a * Signed.cost D.len r + D.h v - D.h x ≤ θ * distance G D.len x y

/-- The radial walk criterion, restricted to tight graphs. A law on the
ambient vertex type is harmless since its values off `T` are unused. -/
def SuffixInput (G : SimpleGraph V) (a θ c : ℝ) : Prop :=
  ∀ (D : Tight G) (Z T : Set V), (G.induce Z).Connected → Disjoint T Z →
    (∀ x ∈ T, ∀ y ∈ T, ∃ p : G.Walk x y, Signed.Minimizes D.len p ∧
      ∀ z ∈ p.support, z ∉ Z) →
    ∃ L : Law V,
      (∀ x ∈ T, ∀ y ∈ T, L.oneMass x - L.oneMass y = D.h x - D.h y) ∧
      (∀ x ∈ T, ∀ y ∈ T, L.cost x y ≤ distance G D.len x y) ∧
      ∀ x ∈ T, ∀ y ∈ T, Access D Z a θ x y → c * distance G D.len x y ≤ L.cost x y

/-- The local conclusions needed in §9. The lower bound uses original
demand lengths and the upper bound uses the shortened distances. -/
def LocalLaw (G : SimpleGraph V) (T : Set V) (h : V → ℝ) (len m : V → V → ℝ)
    (I : Finset ι) (x y : ι → V) (c : ℝ) (L : Law V) : Prop :=
  L.RisesOn G T h ∧
    (∀ v ∈ T, ∀ w ∈ T, L.cost v w ≤ distance G m v w) ∧
    ∀ i ∈ I, c * distance G len (x i) (y i) ≤ L.cost (x i) (y i)

variable [Fintype V]

/-- Even a nonempty cell can have no successful demands. -/
theorem local_empty (gc : G.Connected) (T : Set V) (h : V → ℝ) (len m : V → V → ℝ)
    (hm : Lengths G m) (x y : ι → V) (c : ℝ) :
    LocalLaw G T h len m ∅ x y c (Law.blank 0 le_rfl) := by
  refine ⟨fun _ _ _ _ _ _ _ h => h, ?_, by simp⟩
  intro v _ w _
  simpa only [Law.blank_cost] using hm.dist_nonneg gc v w

namespace Patch.Zone
variable {A : Patch G I} {T : Set V} (B : A.Zone T) {κ θ c : ℝ}

/-- Vertex form of the original local test, after moving the starts to
the common exterior. -/
def Tests (κ : ℝ) : Prop :=
  ∀ i ∈ I, ∃ z ∈ B.Z, ∃ p : G.Walk z (A.x i),
    ∀ {v : V} (q : G.Walk z v) (r : G.Walk v (A.x i)), p = q.append r →
      A.a * Signed.cost A.len r + A.u v - A.u (A.x i) ≤ κ * A.size i

/-- Take the output of geometric extraction on the original network.
The probe need agree only at the refined vertices. -/
theorem tests_of_network {X : Type*} [MetricSpace X] (N : Network X V G) (u : X → ℝ)
    (hd : ∀ x y, distance G A.len x y = dist (N.pt x) (N.pt y))
    (hl : N.len = A.len) (hu : ∀ x, u (N.pt x) = A.u x)
    (hx : ∀ i ∈ I, A.x i ∈ T)
    (hw : ∀ i ∈ I, ∃ z,
      (∀ t r, r + dist t (N.pt (A.x i)) ≤ B.R → N.Outside B.o z t r) ∧
      ∃ p : G.Walk z (A.x i), N.SuffixBound p u A.a (κ * A.size i)) :
    B.Tests κ := by
  intro i hi
  obtain ⟨z, hout, p, hp⟩ := hw i hi
  have hs := B.shift (hx i hi)
  rw [hd] at hs
  refine ⟨z, B.mem_of_outside N hd (hout _ _ hs), p, ?_⟩
  intro v q r he
  simpa only [hl, hu] using hp.vertex q r he

/-- Apply the suffix estimates with the changed lengths and height. -/
theorem access (ht : B.Tests κ) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (small : κ ≤ A.c₀ * θ / 100) (tiny : A.τ ≤ κ / 1000) {i : ι} (hi : i ∈ I) :
    Access A.changed B.Z (A.a / 16) θ (A.x i) (A.y i) := by
  obtain ⟨z, hz, p, hp⟩ := ht i hi
  refine ⟨z, hz, p, ?_⟩
  intro v q r he
  exact A.suffix hi hθ hκ small tiny r (hp q r he)

/-- The simultaneous law with its sign still in the test orientation.
The only external geometric hypothesis is the stated radial criterion. -/
theorem signed_law (rad : SuffixInput G (A.a / 16) θ c) (hc : 0 ≤ c)
    (ht : B.Tests κ) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (small : κ ≤ A.c₀ * θ / 100) (tiny : A.τ ≤ κ / 1000)
    (ends : ∀ i ∈ I, A.x i ∈ T ∧ A.y i ∈ T) :
    ∃ L : Law V, LocalLaw G T A.h A.len A.m I A.x A.y (c * A.c₀ / 3) L := by
  obtain ⟨i, hi⟩ := A.ne
  obtain ⟨z, hz, _⟩ := ht i hi
  have paths : ∀ x ∈ T, ∀ y ∈ T, ∃ p : G.Walk x y,
      Signed.Minimizes A.ell p ∧ ∀ z ∈ p.support, z ∉ B.Z := by
    intro x hx y hy
    obtain ⟨p, hp⟩ := A.ell_lengths.shortest A.connected x y
    exact ⟨p, hp, fun _ h => B.avoids hx hy hp h⟩
  obtain ⟨L, hmass, hu, hl⟩ :=
    rad A.changed B.Z T (B.connected ⟨z, hz⟩) B.disjoint paths
  refine ⟨L.clearNull, L.clearNull_rises ?_, ?_, ?_⟩
  · intro x hx y hy e up
    rw [hmass y hy x hx]
    exact (hu x hx y hy).trans ((A.ell_lengths.dist_le_edge A.connected e).trans_eq
      (abs_of_pos (sub_pos.mpr (A.uphill e up).1)))
  · intro x hx y hy
    rw [L.clearNull_cost]
    exact (hu x hx y hy).trans (A.dist_bounds x y).2
  · intro j hj
    obtain ⟨hx, hy⟩ := ends j hj
    rw [L.clearNull_cost]
    refine le_trans ?_ (hl _ hx _ hy (B.access ht hθ hκ small tiny hj))
    change c * A.c₀ / 3 * A.size j ≤ c * distance G A.ell (A.x j) (A.y j)
    linarith only [mul_le_mul_of_nonneg_left (A.marked_lower hj) hc]

/-- With a negative sign, flip all rows to recover the original
orientation. This conclusion no longer refers to the changed metric. -/
theorem law (rad : SuffixInput G (A.a / 16) θ c) (hc : 0 ≤ c)
    (ht : B.Tests κ) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (small : κ ≤ A.c₀ * θ / 100) (tiny : A.τ ≤ κ / 1000)
    (ends : ∀ i ∈ I, A.x i ∈ T ∧ A.y i ∈ T) (h : V → ℝ)
    (sign : A.h = h ∨ A.h = fun v => -h v) :
    ∃ L : Law V, LocalLaw G T h A.len A.m I A.x A.y (c * A.c₀ / 3) L := by
  obtain ⟨L, hm, hu, hl⟩ := B.signed_law rad hc ht hθ hκ small tiny ends
  rcases sign with he | he
  · rw [he] at hm
    exact ⟨L, hm, hu, hl⟩
  · rw [he] at hm
    refine ⟨L.flipRows, L.flipRows_rises hm, ?_, ?_⟩
    · simpa only [L.flipRows_cost] using hu
    · simpa only [L.flipRows_cost] using hl

#print axioms local_empty
#print axioms tests_of_network
#print axioms access
#print axioms signed_law
#print axioms law

end Patch.Zone
end GNRS.Trace
