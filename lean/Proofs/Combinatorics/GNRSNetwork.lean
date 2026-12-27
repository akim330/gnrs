module

public import Proofs.Combinatorics.GNRSTrace
public import Proofs.Combinatorics.SignedPotential

/-!
# Metric realization of a tight finite graph

A realization supplies edge intervals with disjoint interiors in a
metric space. Both orientations are specified so every subarc can
be read in its direction of travel. The graph distance property
will be used via existence of shortest concatenations of such arcs.
-/

@[expose] public section

noncomputable section
namespace GNRS.Trace
open SimpleGraph

/-- The elementary data of the realization. The paths extend to all
real times by constant continuation. No topology for gluing is required. -/
structure Network (X V : Type*) [MetricSpace X] (G : SimpleGraph V) where
  pt : V → X
  injective : Function.Injective pt
  h : X → ℝ
  len : V → V → ℝ
  pos : ∀ v w, G.Adj v w → 0 < len v w
  tight : ∀ v w, G.Adj v w → len v w = |h (pt w) - h (pt v)|
  path : V → V → ℝ → X
  lip : ∀ v w, G.Adj v w → LipschitzWith 1 (path v w)
  start : ∀ v w, G.Adj v w → path v w 0 = pt v
  finish : ∀ v w, G.Adj v w → path v w (len v w) = pt w
  reverse : ∀ v w, G.Adj v w → ∀ t ∈ Set.Icc 0 (len v w),
    path v w t = path w v (len v w - t)
  interior : ∀ v w, G.Adj v w → ∀ t ∈ Set.Ioo 0 (len v w),
    ∀ u, path v w t ≠ pt u
  disjoint : ∀ v w u z, G.Adj v w → G.Adj u z → h (pt v) < h (pt w) → h (pt u) < h (pt z) →
    ∀ t ∈ Set.Ioo 0 (len v w), ∀ s ∈ Set.Ioo 0 (len u z),
      path v w t = path u z s → v = u ∧ w = z ∧ t = s
  slope : ∀ v w, G.Adj v w → ∀ t ∈ Set.Icc 0 (len v w),
    h (path v w t) - h (pt v) = if h (pt v) < h (pt w) then t else -t

namespace Network

variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)

/-- Vertex height. -/
def height (v : V) : ℝ := N.h (N.pt v)

/-- The coefficient of weighted length in the signed cost. -/
def rate (v w : V) : ℝ := if N.height v < N.height w then -(1/1000) else 2001/1000

/-- Weighted lengths on adjacent vertices. -/
def length (f : C(X, ℝ)) (v w : V) : ℝ :=
  ∫ t in (0 : ℝ)..N.len v w, f (N.path v w t)

lemma symm (v w : V) (e : G.Adj v w) : N.len v w = N.len w v := by
  rw [N.tight v w e, N.tight w v e.symm, abs_sub_comm]

end Network
end GNRS.Trace
