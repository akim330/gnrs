import Proofs.Combinatorics.GNRSWidthScales

/-!
# The finite marker table and recording bags

Each leaf is identified by the exponent, its connected cell and the
integer grid index. The recording bags contain this leaf at every bag
meeting the cell. These are different from the metric attachment
points, which are the chosen centers of the cells.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)
  {z j : ℤ} {C : Set V}

/-- Admissible integer indices for a particular colored cell. -/
def row (z : ℤ) (C : Set V) : Finset ℤ :=
  indices k a ((2 : ℝ)^z) (h ((P.cover z).center C)) ((P.cover z).color C)

/-- One finite list, with no repeated marker names. -/
def table : Finset (ℤ × Set V × ℤ) :=
  P.levels.biUnion fun z => (P.cover z).cells.biUnion fun C =>
    (P.row z C).image fun j => (z, C, j)

theorem entry : (z, C, j) ∈ P.table ↔
    z ∈ P.levels ∧ C ∈ (P.cover z).cells ∧ j ∈ P.row z C := by
  constructor
  · intro h
    obtain ⟨z', hz, h⟩ := mem_biUnion.mp h
    obtain ⟨C', hc, h⟩ := mem_biUnion.mp h
    obtain ⟨j', hj, eq⟩ := mem_image.mp h
    cases eq
    exact ⟨hz, hc, hj⟩
  · rintro ⟨hz, hc, hj⟩
    exact mem_biUnion.mpr ⟨z, hz, mem_biUnion.mpr ⟨C, hc, mem_image.mpr ⟨j, hj, rfl⟩⟩⟩

/-- Marker and extended vertex types. -/
abbrev Mark : Type u := P.table
abbrev X : Type u := V ⊕ P.Mark

/-- The incidence set of a point. -/
def cell : P.X → Set V
  | .inl x => {x}
  | .inr m => m.val.2.1

/-- The attachment point in the original graph. -/
def foot : P.X → V
  | .inl x => x
  | .inr m => (P.cover m.val.1).center m.val.2.1

/-- Dyadic scale, zero at true vertices. -/
def R : P.X → ℝ
  | .inl _ => 0
  | .inr m => (2 : ℝ)^m.val.1

/-- Scalar levels before the fields are added. -/
def H : P.X → ℝ
  | .inl x => h x
  | .inr m => height k a ((2 : ℝ)^m.val.1) m.val.2.2

/-- True points of a station. -/
def anchors (B : Set V) : Set P.X := Sum.inl '' B

/-- The enlarged station. A true point records itself. -/
def record (B : Set V) : Set P.X := {p | ∃ x ∈ B, x ∈ P.cell p}

theorem true_mem {x : V} {B : Set V} : Sum.inl x ∈ P.record B ↔ x ∈ B := by
  simp [record, cell]

theorem anchors_sub (B : Set V) : P.anchors B ⊆ P.record B := by
  rintro _ ⟨x, hx, rfl⟩
  exact (P.true_mem).mpr hx

theorem mark_mem (m : P.Mark) :
    m.val.2.1 ∈ (P.cover m.val.1).cells ∧ m.val.2.2 ∈ P.row m.val.1 m.val.2.1 :=
  (P.entry.mp m.property).2

theorem foot_mem (p : P.X) : P.foot p ∈ P.cell p := by
  cases p with
  | inl => exact Set.mem_singleton _
  | inr m => exact (P.cover _).mem _ (P.mark_mem m).1

theorem cell_connected (p : P.X) : (G.induce (P.cell p)).Connected := by
  cases p with
  | inl x =>
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro ⟨y, hy⟩
    change y = x at hy
    subst y
    exact .rfl
  | inr m => exact (P.cover _).conn _ (P.mark_mem m).1

theorem R_nonneg (p : P.X) : 0 ≤ P.R p := by
  cases p with
  | inl => exact le_rfl
  | inr => unfold R; positivity

theorem incident [Fintype V] {x : V} {p : P.X} (hx : x ∈ P.cell p) :
    distance G l x (P.foot p) ≤ coverBound k * P.R p := by
  cases p with
  | inl v =>
    change x = v at hx
    subst v
    simp [R, foot, P.hl.dist_zero P.gc]
  | inr m => exact (P.cover _).diam _ (P.mark_mem m).1 _ hx _ (P.foot_mem (.inr m))

#print axioms entry
#print axioms true_mem
#print axioms anchors_sub
#print axioms mark_mem
#print axioms foot_mem
#print axioms cell_connected
#print axioms R_nonneg
#print axioms incident

end GNRS.Width.Display
