import Proofs.Combinatorics.GNRSRealMarks
import Proofs.Combinatorics.GNRSRealSubnetwork
import Proofs.Combinatorics.GNRSRealVertices
import Proofs.Combinatorics.GNRSProblem

/-!
# Finite subdivisions preserve the geometric metric

For a finite set containing all original vertices, subdivide at every
point of the set. A route can be read as a trace in the new charts:
cut each of its steps at the finitely many marks strictly inside it,
then use the enclosing new edge in either direction. This works for
unmarked endpoints and for arbitrary turns in the original open edges.

Consequently the new graph is connected, its metric on the marks is the
restriction of the old one, and the new network admits geodesics on the
same ambient space. These are the metric properties of the subdivisions
of §§1–3 of `Research/GNRSChangingLengths.md`.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph

namespace Network
variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)

/-- A length witnessed by a valid trace. The rate is fixed by the network. -/
def Travelling (x y : X) (l : ℝ) : Prop :=
  ∃ p : Data X, Valid N.Piece p ∧ p.src = x ∧ p.dst = y ∧ p.len = l

/-- A bidirectional length witness. Reversing a trace can change its signed
functional, so each direction gets its own trace. -/
def Both (x y : X) (l : ℝ) : Prop := N.Travelling x y l ∧ N.Travelling y x l

lemma both_stop (x : X) : N.Both x x 0 := by
  have h : N.Travelling x x 0 := ⟨Data.stop _, .stop _, rfl, rfl, rfl⟩
  exact ⟨h, h⟩

lemma Travelling.join {N : Network X V G} {x y z : X} {a b : ℝ}
    (p : N.Travelling x y a) (q : N.Travelling y z b) : N.Travelling x z (a + b) := by
  obtain ⟨p, hp, hp₁, hp₂, hp₃⟩ := p
  obtain ⟨q, hq, hq₁, hq₂, hq₃⟩ := q
  exact ⟨p.join q, hp.join hq (hp₂.trans hq₁.symm), hp₁, hq₂,
    congrArg₂ (· + ·) hp₃ hq₃⟩

lemma Both.join {N : Network X V G} {x y z : X} {a b : ℝ}
    (p : N.Both x y a) (q : N.Both y z b) : N.Both x z (a + b) :=
  ⟨p.1.join q.1, (add_comm b a) ▸ q.2.join p.2⟩

/-- A subinterval can be read in either direction as a single valid piece. -/
lemma both_interval {v w : V} (e : G.Adj v w) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ N.len v w) :
    N.Both (N.path v w s) (N.path v w t) (t - s) := by
  refine ⟨⟨arc (N.path v w) (N.lip v w e) (N.rate v w) s t,
    .step ⟨v, w, e, s, t, hs, hst, ht, rfl⟩, rfl, rfl, rfl⟩, ?_⟩
  refine ⟨arc (N.path w v) (N.lip w v e.symm) (N.rate w v)
      (N.len v w - t) (N.len v w - s),
    .step ⟨w, v, e.symm, _, _, sub_nonneg.mpr ht, sub_le_sub_left hst _,
      (sub_le_self _ hs).trans (N.symm v w e).le, rfl⟩, ?_, ?_, ?_⟩
  · exact (N.reverse v w e t ⟨hs.trans hst, ht⟩).symm
  · exact (N.reverse v w e s ⟨hs, hst.trans ht⟩).symm
  · exact sub_sub_sub_cancel_left _ _ _

#print axioms both_stop
#print axioms Travelling.join
#print axioms Both.join
#print axioms both_interval

end Network

namespace Tight
variable {V : Type*} {G : SimpleGraph V} (T : Tight G) [Fintype V] (S : Finset T.Point)
  (hv : ∀ v, T.network.pt v ∈ S)
include hv

/-- A mark-free old subinterval fits within one new chart. Translate both
times by the lower mark and use the reverse chart for the return. -/
lemma sub_free {v w : V} (e : G.Adj v w) (up : T.h v < T.h w) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T.len v w)
    (free : ∀ r ∈ Set.Ioo s t, T.edge e up r ∉ S) :
    (T.subnetwork S).Both (T.edge e up s) (T.edge e up t) (t - s) := by
  obtain ⟨x, y, a, rfl, rfl, hl, hr⟩ := T.enclosing_gap S hv e up hs hst ht free
  have ha : (T.subdivision S).Adj x y := Or.inl ⟨a⟩
  have hs' := sub_nonneg.mpr hl
  have hle := sub_le_sub_right hst.le a.lo
  have ht' : t - a.lo ≤ dist x.val y.val := by
    rw [a.length_eq]
    exact sub_le_sub_right hr _
  have h := (T.subnetwork S).both_interval ha hs' hle ht'
  change (T.subnetwork S).Both (T.subpath S x y (s - a.lo)) (T.subpath S x y (t - a.lo))
    (t - a.lo - (s - a.lo)) at h
  rwa [T.subpath_up a, a.run_eq ⟨hs', hle.trans ht'⟩, a.run_eq ⟨hs'.trans hle, ht'⟩,
    add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right] at h

/-- Cut at all the interior marks. The lengths add in the original
arclength coordinates regardless of the chosen order of cuts. -/
lemma sub_interval {v w : V} (e : G.Adj v w) (up : T.h v < T.h w) :
    ∀ s t, 0 ≤ s → s < t → t ≤ T.len v w →
      (T.subnetwork S).Both (T.edge e up s) (T.edge e up t) (t - s) := by
  refine T.split_marks S e up (fun s t =>
    (T.subnetwork S).Both (T.edge e up s) (T.edge e up t) (t - s))
    (T.sub_free S hv e up) ?_
  intro s r t _ _ _ _ _ p q
  have h := p.join q
  rwa [sub_add_sub_cancel'] at h

/-- Original routes transfer to the subdivision, including zero steps. -/
theorem sub_route {x y : T.Point} {l : ℝ} (p : T.Route x y l) :
    (T.subnetwork S).Travelling x y l := by
  induction p with
  | stop x => exact ((T.subnetwork S).both_stop x).1
  | @step v w e up s t hs ht =>
    rcases lt_trichotomy s t with h | rfl | h
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
      exact (T.sub_interval S hv e up s t hs.1 h ht.2).1
    · rw [sub_self, abs_zero]
      exact ((T.subnetwork S).both_stop _).1
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact (T.sub_interval S hv e up t s ht.1 h hs.2).2
  | join _ _ p q => exact p.join q

/-- The new edge system realizes every distance in the old space. -/
theorem sub_geodesic : Geodesic (T.subnetwork S).Piece :=
  fun x y => T.sub_route S hv (T.distance_route x y)

/-- Nonempty even when the original graph has no edge. -/
theorem sub_connected : (T.subdivision S).Connected := by
  obtain ⟨v⟩ := T.connected.nonempty
  exact { preconnected := (T.subnetwork S).preconnected (T.sub_geodesic S hv)
          nonempty := ⟨⟨_, hv v⟩⟩ }

/-- The new tight finite graph, with exactly the same vertex heights and
edge lengths as the network in the original geometric graph. -/
def sub_tight : Tight (T.subdivision S) where
  connected := T.sub_connected S hv
  len := (T.subnetwork S).len
  h := (T.subnetwork S).height
  pos := (T.subnetwork S).pos
  tight := (T.subnetwork S).tight

/-- The subdivision metric between any two marked points equals their
original distance, with a minimizing graph walk as witness. -/
theorem sub_vertex_dist (x y : S) :
    ∃ p : (T.subdivision S).Walk x y, Signed.Minimizes (T.sub_tight S hv).len p ∧
      dist x.val y.val = Signed.cost (T.sub_tight S hv).len p :=
  (T.subnetwork S).vertex_minimum (T.sub_geodesic S hv) x y

/-- The subdivision's original metric is already reduced in the convention
of `GNRS.Problem`: assign ambient distances even on nonedges. -/
theorem sub_distance :
    Problem.distance (T.subdivision S) (T.sub_tight S hv).len = (fun x y => dist x.val y.val) := by
  funext x y
  obtain ⟨_, hp, hd⟩ := T.sub_vertex_dist S hv x y
  exact (Problem.distance_eq hp).trans hd.symm

#print axioms sub_free
#print axioms sub_interval
#print axioms sub_route
#print axioms sub_geodesic
#print axioms sub_connected
#print axioms sub_tight
#print axioms sub_vertex_dist
#print axioms sub_distance

end Tight
end GNRS.Trace
