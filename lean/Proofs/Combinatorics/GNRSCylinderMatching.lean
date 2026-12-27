import Proofs.Combinatorics.GNRSCylinderRooted
import Proofs.Combinatorics.GNRSDepthNarrow
import Proofs.Combinatorics.GNRSChannelAnnulus
import Proofs.Combinatorics.GNRSBendSurfaceClique

/-!
# Chord obstructions at intermediate gates of a real disk

A matching in the society strictly before the selected gates
is separated from the annulus behind them. Thus the full clique
exclusions apply to it. Nothing about the rest of the graph
beyond the original perimeter is assumed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

namespace Halo

variable (h : Halo G Z K R D₀ L)

lemma narrow : Surface.Narrow G h.rest Set.univ Z :=
  fun _ _ _ _ e => ⟨e.1.1,e.2⟩

theorem excludes (no : Surface.NoBiclique G Z t) :
    ¬ Problem.Minor (⊤ : SimpleGraph (Fin (t+t))) h.rest := by
  intro m
  let f : V → (Set.univ : Set V) := fun x => ⟨x,trivial⟩
  have inj : Function.Injective f := fun _ _ e => congrArg Subtype.val e
  exact h.narrow.excludes no (((Lift.banks t).trans m).injective_map f inj (fun _ _ e => e))

lemma on_rest (e : h.rest.Adj x y) : x ∈ exterior h.core L.get :=
  Depth.Boundary.on_exterior (show Depth.Boundary G Z h.core L.get h.closed from
    h.disk.closed) e

end Halo

namespace Oriented
open Bend

variable {U : Channel P n d} {b q : ℕ}
  {h : Halo G Z K R D₀ (U.wheel b).rim}
  {l : Halo G Z K R D₀ (U.wheel a).rim}
  {M : Family n} {B : Chord n → Set V}
  (u : Nest G Z K R D₀ U) (o : Oriented U b h) (v : Oriented U a l)

include u o v

/-- All chords already have their roots on the gate row. -/
theorem realize (ha : 1 ≤ a) (gap : a+2*p < b) (bd : b ≤ d)
    (m : Matching M) (routes : Ear.Routes h.rest
      (l.coreᶜ ∪ Set.range (U.stop (a-1))) (U.stop (a-1)) M B) :
    ∃ A : Annulus h.rest M p, A.cell = U.branches h.rest a M B := by
  apply U.realize ha (by omega) m routes
  · exact fun _ z => z.2.resolve_left (fun f => f (v.band_core u ha (by omega) z.1))
  exact fun _ x _ _ => o.band_edge u ha gap bd x

/-- A whole family of nested crosses is impossible on the inner
gates, even if the matching uses other, unrelated chords. -/
theorem no_nested (no : Depth.Surface.NoBiclique G Z t)
    (ha : 1 ≤ a) (gap : a+2*(t+t) < b) (bd : b ≤ d)
    (m : Matching M) (routes : Ear.Routes h.rest
      (l.coreᶜ ∪ Set.range (U.stop (a-1))) (U.stop (a-1)) M B)
    (wide : PairGrid.needed (t+t) ≤ q) : ¬ Nested M q := by
  obtain ⟨A,_⟩ := o.realize u v ha gap bd m routes
  exact fun bad => h.excludes no (A.nested_clique bad wide)

theorem no_successive {k : ℕ} {z : Fin n}
    (no : Depth.Surface.NoBiclique G Z t) (ha : 1 ≤ a) (gap : a+2*(t+t) < b) (bd : b ≤ d)
    (m : Matching M) (routes : Ear.Routes h.rest
      (l.coreᶜ ∪ Set.range (U.stop (a-1))) (U.stop (a-1)) M B)
    (wide : 2*((t+t)*(t+t))+1 ≤ q) (thick : 2*(t+t) ≤ k) :
    IsEmpty (Successive M z q k) := by
  obtain ⟨A,_⟩ := o.realize u v ha gap bd m routes
  exact ⟨fun bad => h.excludes no (A.surface_clique bad (by omega) wide thick)⟩

#print axioms realize
#print axioms no_nested
#print axioms no_successive

end Oriented
#print axioms Halo.narrow
#print axioms Halo.excludes
#print axioms Halo.on_rest
end GNRS.Flat
