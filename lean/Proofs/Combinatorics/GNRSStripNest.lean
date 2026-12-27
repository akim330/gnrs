import Proofs.Combinatorics.GNRSStripSurvey

/-!
# A survey from the oriented nested circuits

The open part at row t is the interior of its disk. Use the
outside bank of the active cycle as a common planar graph. No
edge based inside the open part can leave the disk, and while
it is in the society it belongs to this common bank.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P : SimpleGraph V}
  {Z K R S : Set V} {D₀ : Column.Rotation P}
  {n d u q a c : ℕ} {U : Channel P n d} {T : Channel H n q}
  {l : Halo G Z K R D₀ (U.wheel (u+c)).rim}

namespace Nest

/-- Allow an arbitrary labeling of each row which gives the
desired orientation. -/
def gap (G : SimpleGraph V) (Z K R : Set V) (D₀ : Column.Rotation P)
    (U : Channel P n d) (t : ℕ) : Set V :=
  {x | ∃ h : Halo G Z K R D₀ (U.wheel t).rim,
    Oriented U t h ∧ x ∈ h.core \ nodes (U.wheel t).rim}

variable (s : Nest G Z K R D₀ U)
include s

/-- Only the cyclic lists and the interiors of the radial paths
are needed to match a channel hosted in another graph. -/
theorem survey_exact (pos : 1 ≤ a) (space : a+8 ≤ c) (size : c ≤ q) (depth : u+c ≤ d)
    (rim : ∀ t ≤ c, (T.wheel t).rim = (U.wheel (u+t)).rim)
    (mid : ∀ t < c, T.mid t = U.mid (u+t))
    (use : T.band a (c-a) ⊆ S)
    (edge : ∀ ⦃x y⦄, x ∈ S → y ∈ S → H.Adj x y → l.rest.Adj x y) :
    ∃ u₀ : Survey T S K a c, u₀.openSide = fun t => gap G Z K R D₀ U (u+t) := by
  refine ⟨⟨l.index.bank l.sign,fun t => gap G Z K R D₀ U (u+t),
    pos,space,size,?_,use,?_,?_,?_,?_⟩,rfl⟩
  · rw [rim _ le_rfl]
    simpa using (l.index.no_cross l.cycle l.nz).clear
  · rintro t _ _ x ⟨_,_,h⟩
    exact h.1.1
  · intro t low high
    obtain ⟨h,o⟩ := s.orient (u+t) (by omega) (by omega)
    rintro x (⟨r,lo,hi,m⟩|⟨r,lo,hi,j,m⟩)
    · rw [rim r (by omega)] at m
      exact ⟨h,o,o.behind s (by omega) (by omega) (by omega) m,
        Set.disjoint_left.mp (U.apart (u+r) (by omega) (u+t) (by omega) (by omega)) m⟩
    rw [mid r (by omega)] at m
    exact ⟨h,o,o.mid_core s (by omega) (by omega) (by omega) j m,
      Set.disjoint_left.mp (U.clear (u+r) (by omega) j (u+t) (by omega)) m⟩
  · intro t _ tc r rt
    rw [rim r (by omega)]
    apply Set.disjoint_left.mpr
    rintro x ⟨h,o,m⟩ b
    rcases rt.eq_or_lt with rfl|lt
    · exact m.2 b
    exact h.free (o.before (u+r) (by omega)) b m.1
  intro t _ tc x y ⟨h,o,m⟩ sx sy e
  have a := edge sx sy e
  have deep := (h.disk.closed x m.1 (fun u => m.2 (List.mem_iff_get.mpr u)) y
    a.2.2 a.1.1).1
  refine ⟨l.bank_of_rest (h.near m.1) a,?_⟩
  rw [rim t tc.le]
  exact or_iff_not_imp_right.mpr fun n => ⟨h,o,deep,n⟩

/-- Forget the specific description of the open side of each circuit. -/
theorem survey (pos : 1 ≤ a) (space : a+8 ≤ c) (size : c ≤ q) (depth : u+c ≤ d)
    (rim : ∀ t ≤ c, (T.wheel t).rim = (U.wheel (u+t)).rim)
    (mid : ∀ t < c, T.mid t = U.mid (u+t))
    (use : T.band a (c-a) ⊆ S)
    (edge : ∀ ⦃x y⦄, x ∈ S → y ∈ S → H.Adj x y → l.rest.Adj x y) :
    Nonempty (Survey T S K a c) := by
  obtain ⟨v,_⟩ := s.survey_exact pos space size depth rim mid use edge
  exact ⟨v⟩

#print axioms survey_exact
#print axioms gap
#print axioms survey
end Nest
end GNRS.Flat
