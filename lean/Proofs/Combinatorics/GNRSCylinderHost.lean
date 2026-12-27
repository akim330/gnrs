import Proofs.Combinatorics.GNRSCylinderEnvelope

/-!
# Transfer of the strip hypotheses to the host graph

The band for the mesh lies farther in than the rooted matching.
The first test of crookedness is still on a later row. Change
graphs without changing the correspondence of the ports or any
of the chord reserves.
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

omit [Fintype V] in
lemma _root_.GNRS.Flat.Channel.Available.ready {V : Type*} {P H : SimpleGraph V}
    {n d r a b q : ℕ} {U : Channel P n d} {S : Set V} (e : U.Available H r q)
    (c : U.Ready S (r+a) b) (positive : 1 ≤ a) (room : a+b ≤ q) :
    e.channel.Ready S a b := by
  refine ⟨positive,room,?_,?_⟩
  · rw [e.channel_rim (by omega)]
    exact c.inside
  rw [e.channel_band room,e.channel_rim (by omega)]
  exact c.outside

include u v o in
theorem envelope_excludes (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d)
    (no : Depth.Surface.NoBiclique G Z t) :
    ¬ Problem.Minor (completeGraph (Fin (t+t))) (h.envelope l) := by
  intro m
  exact h.excludes no (m.injective_map id Function.injective_id
    (fun _ _ e => o.envelope_sub u v ha ab bd e))

/-- A way to specify which side the paths are allowed to use,
relative to a still earlier gate row. -/
def _root_.GNRS.Flat.Halo.gated (l : Halo G Z K R D₀ L) (g : Fin n → V) :=
  l.coreᶜ ∪ Set.range g

variable {c : ℕ} {t₀ : Halo G Z K R D₀ (U.wheel c).rim} (w : Oriented U c t₀)

include u w v in
lemma early (hc : 1 ≤ c) (ca : c < a) (ad : a ≤ d) :
    t₀.gated (U.stop (c-1)) ⊆ l.coreᶜ := by
  refine Set.Subset.trans ?_ (v.earlier u w hc ca ad)
  rintro x (m|⟨i,rfl⟩)
  · exact .inl m
  exact t₀.in_society (U.stop_rim hc (by omega) i)

include u w v in
lemma routes {M : Bend.Family n} {B : Bend.Chord n → Set V} (hc : 1 ≤ c)
    (ca : c < a) (ad : a ≤ d)
    (p : Ear.Routes h.rest (t₀.gated (U.stop (c-1))) (U.stop (c-1)) M B) :
    Ear.Routes (h.envelope l) (t₀.gated (U.stop (c-1))) (U.stop (c-1)) M B := by
  have away := v.early u w hc ca ad
  refine ⟨?_,p.disjoint⟩
  intro e m
  have body := p.route e m
  refine ⟨body.sub,body.conn.mono ?_,body.ends⟩
  intro x y edge
  have adj : h.rest.Adj x.val y.val := edge
  exact l.admitted h (l.outside_edge (away (body.sub x.property)) adj.1.1 adj.2.1 adj.2.2)

include u w v o in
theorem in_host {k : ℕ} (hc : 2*k+2 < c) (ca : c < a)
    (ab : a < b) (bd : b ≤ d) (kn : 2*k+2 ≤ n) (big : 4 ≤ k)
    (m : Ear.Crooked h.rest S (U.wheel b).rim.get k) :
    Ear.Crooked (h.envelope l) (t₀.gated (U.stop (c-1))) (U.stop (c-1)) k := by
  obtain ⟨M,B,cr,card,p⟩ := o.rooted u w hc (ca.trans ab) bd kn big m
  exact ⟨M,B,cr,card,v.routes u w (by omega) ca (by omega) p⟩

#print axioms envelope_excludes
#print axioms early
#print axioms routes
#print axioms in_host

end Oriented
#print axioms Channel.Available.ready
#print axioms Halo.gated
end GNRS.Flat
