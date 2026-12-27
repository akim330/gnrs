module

public import Proofs.Combinatorics.GNRSChannelRingSparse
public import Proofs.Combinatorics.GNRSRoundStrip

/-!
# Every required edge lies in the surviving annulus

The only delicate edges have both endpoints on a cutting wheel.
Deleting all unused wheel chords makes the graph of the surviving
band a subgraph of the actual annulus defined by the two sheets.
-/

@[expose] public section

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List Round

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D₀ : Column.Rotation G}
  {n D a b : ℕ} {S : Set V} {U : Channel G n D}

theorem strip_live {C : Sheet D₀ S (U.wheel a).rim} {H : Sheet D₀ S (U.wheel b).rim}
    (ab : a < b) (bd : b ≤ D) (fit : U.band a (b-a) ⊆ C.zone H) :
    Steiner.internal U.sparse (U.band a (b-a)) ≤ C.strip H := by
  rintro x y ⟨e,m,t⟩
  have l := fit m
  have r := fit t
  rw [C.strip_iff H (U.apart _ (by omega) _ bd ab.ne),C.tile,H.tile]
  refine ⟨⟨?_,l.1,r.1⟩,or_iff_not_imp_left.mpr ?_⟩
  · by_cases p : x ∈ (U.wheel a).rim
    · by_cases q : y ∈ (U.wheel a).rim
      · exact C.boundary (e.2 a (by omega) p q)
      exact (C.off_edge r.1 q e.1.symm).symm
    exact C.off_edge l.1 p e.1
  intro h
  have z : H.graph.Adj x y ∧ x ∈ H.face ∧ y ∈ H.face := not_not.mp h
  exact e.2 b bd (by_contra fun f => l.2 ⟨z.2.1,f⟩) (by_contra fun f => r.2 ⟨z.2.2,f⟩)
end GNRS.Flat.Channel
