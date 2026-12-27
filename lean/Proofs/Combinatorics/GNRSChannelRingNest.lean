import Proofs.Combinatorics.GNRSChannelAnnulusBase
import Proofs.Combinatorics.GNRSCylinderNest

/-!
# Nesting every channel on a planar graph

Use the original wheel blocks and incoming radial interiors as
a cylindrical minor. Its first row may use arbitrary new labels,
so no condition on the exterior order is needed for this step.
One contact with a connected old rim then determines the sign
at every nonterminal row.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Disc Round Set

variable {V : Type*} {G P : SimpleGraph V} {n d r s : ℕ}
  {K Z R : Set V} (U : Channel P n d)

/-- Dummy boundary labels on the first wheel give a drum with
d+1 rows. The only labels used are the starts of the original
wheel blocks. -/
def drum : Drum P univ (U.wheel 0).start n (d+1) where
  cell r j := U.base 0 j r
  inside _ _ _ := subset_univ _
  conn r hr j := U.base_conn (by omega) j
  sep i hi k hk j l ne := U.base_dis (by omega) (by omega) ne.symm
  across r _ _ _ e := U.base_across 0 r e
  along i hi j := U.base_down (i := j) (by omega)
  order := ⟨id,strictMono_id,fun j => U.core 0 j 0 ((U.wheel _).line j).start⟩
  deep i hi pos j := by
    apply Set.disjoint_left.mpr
    rintro z h ⟨l,rfl⟩
    exact Set.disjoint_left.mp (U.base_dis (a := 0) (s := 0) (r := i)
      (by omega) (by omega) (.inr pos.ne')) h (U.core 0 l 0 ((U.wheel _).line l).start)

theorem traces (r) : U.drum.Traces r (U.wheel r) := by
  intro j z m
  exact U.core 0 j r (by simpa using m)

variable [Fintype V] {D₀ : Column.Rotation P}

/-- Every interior wheel separates all earlier wheels from all
later wheels in every planar rotation. -/
theorem nested (I : Indexing D₀ (U.wheel r).rim) (hr : 0 < r) (rd : r < d) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      (∀ s < r, Drum.AtSide I (nodes (U.wheel s).rim) σ) ∧
      (∀ s, r < s → s ≤ d → Drum.AtSide I (nodes (U.wheel s).rim) (-σ)) := by
  obtain ⟨σ,m,left,right⟩ := (U.traces r).nested I hr (by omega)
  exact ⟨σ,m,fun s h => (left s h).smaller (U.traces s).on_level,
    fun s rs sd => (right s rs (by omega)).smaller (U.traces s).on_level⟩

theorem nest_of_contact (D₀ : Column.Rotation P) (b : Casing G P Z K R)
    (near : ∀ r, 0 < r → r ≤ d → nodes (U.wheel r).rim ⊆ K \ R)
    (mid : ∀ r, 0 < r → r < d → ∀ j, nodes (U.mid r j) ⊆ K \ R)
    (contact : (R ∩ nodes (U.wheel 0).rim).Nonempty) :
    Nest G Z K R D₀ U := by
  refine ⟨near,mid,?_⟩
  intro r hr rd
  let I := (U.wheel r).circuit.labeling D₀
  obtain ⟨σ,m,left,right⟩ := U.nested I hr rd
  have dis : Disjoint R (nodes (U.wheel r).rim) :=
    Set.disjoint_right.mpr fun _ t => (near r hr rd.le t).2
  have shore := (left 0 hr).same b.outer dis contact
  exact ⟨⟨b,(U.wheel r).circuit,I,σ,m,shore⟩,left,right⟩

#print axioms drum
#print axioms traces
#print axioms nested
#print axioms nest_of_contact

end GNRS.Flat.Channel
