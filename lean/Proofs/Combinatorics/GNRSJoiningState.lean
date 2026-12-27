import Proofs.Combinatorics.GNRSJoiningGap
import Proofs.Combinatorics.GNRSJoiningBase
import Proofs.Combinatorics.GNRSTilesInstall

/-!
# The state after the second strip

Two rings of a common society are joined by a second strip. `Tie` lists
the choices made on the strip: the two dividing bars, the later rows of
both rings, the two forks, and the new ring with its channel. The rows
of the new channel are the rows r+c₁ to r+c₁+δ of the first ring.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc List Column Depth Depth.Surface Round Flat Steiner Bend Strip Function
  Flat.ThreeCuts.Second Flat.Channel.Fan

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ}
  {f : Fin q → List V} {i : Fin q} {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ N M : ℕ}

/-- A framed second strip, divided at the bars x and y, and the ring
around it with w columns and δ rows. -/
structure Tie (tw : Twin a A h g W K ℓ N M) {D₀ : Column.Rotation (tw.act 0).P}
    {D₁ : Column.Rotation (tw.act 1).P} {r c₁ q₁ k w₀ : ℕ} {b : tw.Cut 0 D₀ r c₁ q₁}
    {b' : tw.Cut 1 D₁ r c₁ q₁} (σ : b.Second b' k w₀) (w δ : ℕ) where
  framed : σ.Framed
  pos : 0 < k
  some : 0 < δ
  /-- The bars x and y divide the strip, and δ bars on both sides lead
  the rails of the new ring. -/
  x : ℕ
  y : ℕ
  cut : σ.Cut x y
  sel : Selection σ.w σ.l x y (σ.l+k+1) δ
  /-- Both rings have two more rows after those of the new ring. -/
  more₀ : r+c₁+δ+2 < tw.deep 0
  more₁ : r+c₁+δ+2 < tw.deep 1
  h₀ : Halo (internal tw.E₂ tw.T₂) (Z ∪ W) (tw.act 0).K (nodes (tw.act 0).L) D₀
    ((tw.act 0).U.wheel (r+c₁+δ+1)).rim
  h₁ : Halo (internal tw.E₂ tw.T₂) (Z ∪ W) (tw.act 1).K (nodes (tw.act 1).L) D₁
    ((tw.act 1).U.wheel (r+c₁+δ+1)).rim
  o₀ : Oriented (tw.act 0).U (r+c₁+δ+1) h₀
  o₁ : Oriented (tw.act 1).U (r+c₁+δ+1) h₁
  f₀ : First cut h₀ (tw.act 0).robust
  f₁ : Last cut h₁ (tw.act 1).robust
  /-- The complementary arcs of the two active wheels. -/
  M₀ : List V
  M₁ : List V
  same₀ : Same ((tw.act 0).U.wheel (r+c₁)).rim (Depth.Strip.two σ.box.a σ.box.U σ.box.b M₀)
  same₁ : Same ((tw.act 1).U.wheel (r+c₁)).rim (Depth.Strip.two σ.box.c σ.box.O σ.box.r M₁)
  /-- The columns under the strip miss the ring. -/
  short : ∀ t (ht : t < σ.w), x+1 < t → t+1 < y →
    Disjoint ((tw.act 0).U.fullColumn (r+c₁) (r+c₁+δ+1) (σ.f ⟨t,ht⟩)) f₀.rest ∧
    Disjoint ((tw.act 1).U.fullColumn (r+c₁) (r+c₁+δ+1) (σ.g ⟨t,ht⟩)) f₁.rest
  ring : Ring (loopGraph cut f₀ f₁) (loopSet cut f₀ f₁) (σ.outerRim M₀ M₁) (loopRim cut f₀ f₁)
  robust : Biconnected (loopGraph cut f₀ f₁) (loopSet cut f₀ f₁)
  U : Channel (loopGraph cut f₀ f₁) w δ
  crossing : Crossing U (loopSet cut f₀ f₁) (nodes (σ.outerRim M₀ M₁))
    (nodes (loopRim cut f₀ f₁))
  /-- The new columns, which are columns of the first ring. -/
  col : Fin w → Fin (tw.cols 0)
  inc : StrictMono col
  side : (∀ j t, col j < σ.f t) ∨ ∀ j t, σ.f t < col j
  start : U.start = fun v u => (tw.act 0).U.start (r+c₁+v) (col u)
  stop : U.stop = fun v u => (tw.act 0).U.stop (r+c₁+v) (col u)
  mid : U.mid = fun v u => (tw.act 0).U.mid (r+c₁+v) (col u)
  later : ∀ v ≤ δ, ∀ t, v < t → t ≤ δ+1 → ∀ u,
    Disjoint ((tw.act 0).U.privatePath (r+c₁+t) (r+c₁+δ+1) u) (nodes (U.wheel v).rim)
  block : ∀ v ≤ δ, ∀ u, ((tw.act 0).U.wheel (r+c₁+v)).block (col u) <+: (U.wheel v).block u

namespace Tie
variable {tw : Twin a A h g W K ℓ N M} {D₀ : Column.Rotation (tw.act 0).P}
  {D₁ : Column.Rotation (tw.act 1).P} {r c₁ q₁ k w₀ : ℕ} {b : tw.Cut 0 D₀ r c₁ q₁}
  {b' : tw.Cut 1 D₁ r c₁ q₁} {σ : b.Second b' k w₀} {w δ : ℕ} (o : Tie tw σ w δ)

include o in
theorem room₀ : r+c₁+δ+1 < tw.deep 0 := (Nat.lt_succ_self _).trans o.more₀
include o in
theorem room₁ : r+c₁+δ+1 < tw.deep 1 := (Nat.lt_succ_self _).trans o.more₁

/-- The new ring, its graph and its two rims. -/
abbrev loop : Set V := loopSet o.cut o.f₀ o.f₁
abbrev graph : SimpleGraph V := loopGraph o.cut o.f₀ o.f₁
abbrev outer (o : Tie tw σ w δ) : List V := σ.outerRim o.M₀ o.M₁
abbrev bare : List V := loopRim o.cut o.f₀ o.f₁

/-- What the second compression leaves of the common society, and the
new cell, to which the ring is added. -/
def core (o : Tie tw σ w δ) : Set V := survivors (tw.T₂ ∩ σ.keep) σ.patch {o.outer}
def cell : Set V := o.core ∪ o.loop

/-- The graph of the new cell. -/
def net : SimpleGraph V := internal (internal σ.net o.core) o.core ⊔ o.graph

/-- The surface below the new cell. -/
def shore : Set V := tw.S' ∪ o.h₀.core ∪ o.h₁.core ∪ beamSet o.cut o.f₀ o.f₁

/-- The vertices deleted by the second compression. -/
abbrev paid (_ : Tie tw σ w δ) : Set V := tw.T₂ ∩ σ.dead

/-- The new ring in the new cell. -/
def active (o : Tie tw σ w δ) {Z' : Set V} (meet : o.core ∩ o.loop = nodes o.outer)
    (clean : Disjoint o.loop Z') : Active o.net o.cell Z' o.bare w δ :=
  Active.install _ o.ring o.robust o.crossing meet clean

#print axioms room₀
#print axioms room₁
#print axioms active
end Tie
end GNRS.Tiles
