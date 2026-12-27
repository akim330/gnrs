import Proofs.Combinatorics.GNRSStripColumns

/-!
# Gates on both sides of a two-wheel search

The selected outgoing column starts are the terminals of the
Menger test. In either collar an undeleted row and column reach
one of those terminals. This guarantees protection of the entire
rim, even when there are many more vertices than terminals.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
    {Z K R J S D X Y : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y : V}


namespace Channel

/-- The selected starts of radial paths leading away from a wheel. -/
def outgoing (U : Channel P n d) (a : ℕ) (f : Fin k → Fin n) :=
  Set.range (U.start a ∘ f)

omit [Fintype V] in
lemma outgoing_sub (U : Channel P n d) (ad : a < d) (f : Fin k → Fin n) :
    U.outgoing a f ⊆ nodes (U.wheel a).rim := by
  rintro _ ⟨j,rfl⟩
  exact (U.wheel a).sub _ (U.first a ad _)

#print axioms outgoing
#print axioms outgoing_sub
end Channel

namespace Oriented

variable {l : Halo G Z K R D₀ (U.wheel a).rim}
  {j : Halo G Z J S D₁ (T.wheel a').rim}
  {f : Fin k → Fin n} {g : Fin k → Fin n'}

/-- The k earlier rows need no prescribed alignment relative to
the choice of the k gates, only the usual column incidences. -/
theorem gateway (u : Nest G Z K R D₀ U) (v : Oriented U a l) (kept : l.Local H)
    (out : Disjoint X K) (inj : Function.Injective f)
    (hk : 0 < k) (ka : k < a) (ad : a < d) :
    Gateway H (nodes (U.wheel a).rim) (U.outgoing a f) X k := by
  refine ⟨U.outgoing_sub ad f,⟨_,⟨⟨0,hk⟩,rfl⟩⟩,kept.rim,?_⟩
  intro D small
  obtain ⟨r,free⟩ := Route.untouched
    (fun r : Fin k => nodes (U.wheel (r.val+1)).rim)
    (fun i j ne => U.apart _ (by omega) _ (by omega) (by omega)) small
  obtain ⟨p,off⟩ := Route.untouched
    (fun i => U.column 1 (a+1) (f i))
    (fun i j ne => U.columns ad (inj.ne ne)) small
  obtain ⟨b,o⟩ := u.orient (r.val+1) (by omega) (by omega)
  refine ⟨b.core,o.behind u (by omega) (by omega) ad.le,
    out.mono_right (fun _ m => m.1),?_⟩
  intro x hx y hy e
  have raw := kept.sub e
  have on : y ∈ (U.wheel (r.val+1)).rim := by
    by_contra n
    exact hx (b.disk.closed y hy (fun t => n (List.mem_iff_get.mpr t)) x
      raw.2.1 raw.1.1.symm).1
  exact ⟨Set.disjoint_left.mp (U.apart _ (by omega) _ ad.le (by omega)) on,
    U.start a (f p),⟨p,rfl⟩,v.column_gate u kept (by omega) (by omega) ad free on _ off⟩

/-- Menger at the prescribed gates, with explicit witness paths
and a separator of the entire rims in the low case. -/
theorem gates_or_divider (u : Nest G Z K R D₀ U) (v : Oriented U a l)
    (s : Nest G Z J S D₁ T) (t : Oriented T a' j)
    (dis : Disjoint K J) (left : l.Local H) (right : j.Local H)
    (inj : Function.Injective f) (inj' : Function.Injective g)
    (hk : 0 < k) (ka : k < a) (ka' : k < a') (ad : a < d) (ad' : a' < d') :
    Grid.Linkage H (U.outgoing a f) (T.outgoing a' g) k ∨
      ∃ D, Divider H (nodes (U.wheel a).rim) (nodes (T.wheel a').rim)
        (U.outgoing a f) (T.outgoing a' g) D k := by
  have x : U.outgoing a f ⊆ K := fun _ m => (l.rim (U.outgoing_sub ad f m)).1
  have y : T.outgoing a' g ⊆ J := fun _ m => (j.rim (T.outgoing_sub ad' g m)).1
  exact (v.gateway u left (dis.symm.mono_left y) inj hk ka ad).alternative
    (t.gateway s right (dis.mono_left x) inj' hk ka' ad')

#print axioms gateway
#print axioms gates_or_divider
end Oriented
end GNRS.Flat
