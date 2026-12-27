import Proofs.Combinatorics.GNRSWidthMetric

/-!
# Separation and number of markers recorded together

Distinct indices at one scale and odd residues across scales give
the same lower bound. The common-bag coloring is essential when the
index and the scale agree.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

  {i : Fin (n+1)} {p q : P.X} {x : V}
  {z t j j' : ℤ} {C C' : Set V}

/-- Even when the two cells are disjoint, meeting one bag at a
common scale and index identifies their colors and thus the cells. -/
theorem same_cell (hc : C ∈ (P.cover z).cells) (hc' : C' ∈ (P.cover z).cells)
    (hi : T.Hits C i) (hi' : T.Hits C' i)
    (hj : j ∈ P.row z C) (hj' : j ∈ P.row z C') : C = C' := by
  apply (P.cover z).proper _ hc _ hc' _ hi hi'
  apply (indices_spec hj).1.unique (indices_spec hj').1
  · exact Nat.lt_succ_of_le ((P.cover z).bounded _ hc)
  · exact Nat.lt_succ_of_le ((P.cover z).bounded _ hc')

theorem two_marks (hc : C ∈ (P.cover z).cells) (hc' : C' ∈ (P.cover t).cells)
    (hi : T.Hits C i) (hi' : T.Hits C' i)
    (hj : j ∈ P.row z C) (hj' : j' ∈ P.row t C') (ne : (z,C,j) ≠ (t,C',j')) :
    unit k a * min ((2 : ℝ)^z) ((2 : ℝ)^t) ≤
      |height k a ((2 : ℝ)^z) j - height k a ((2 : ℝ)^t) j'| := by
  have hb := unit_pos k P.pos
  rcases lt_trichotomy z t with l | e | g
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le).trans
      (finer_apart P.pos l (indices_spec hj).1 j')
  · subst t
    rw [min_self]
    apply index_apart (mul_pos hb (by positivity))
    rintro rfl
    exact ne (by rw [P.same_cell hc hc' hi hi' hj hj'])
  · rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le).trans
      (finer_apart P.pos g (indices_spec hj').1 j)

/-- Pairwise spacing at every station contained in a single recording bag. -/
theorem apart (hp : p ∈ P.record (T.bag i)) (hq : q ∈ P.record (T.bag i)) (ne : p ≠ q) :
    unit k a * min (P.R p) (P.R q) ≤ |P.H p - P.H q| := by
  have zero (u : P.X) : min 0 (P.R u) = 0 := min_eq_left (P.R_nonneg u)
  cases p with
  | inl x =>
    rw [show P.R (.inl x) = 0 from rfl, zero, mul_zero]
    exact abs_nonneg _
  | inr m =>
    cases q with
    | inl y =>
      rw [min_comm, show P.R (.inl y) = 0 from rfl, zero, mul_zero]
      exact abs_nonneg _
    | inr n =>
      obtain ⟨x, hx, hx'⟩ := hp
      obtain ⟨y, hy, hy'⟩ := hq
      exact P.two_marks (P.mark_mem m).1 (P.mark_mem n).1
        ⟨x, hx', hx⟩ ⟨y, hy', hy⟩ (P.mark_mem m).2 (P.mark_mem n).2
        (fun e => ne (congrArg Sum.inr (Subtype.ext e)))

/-- The tag is used only for positive-scale points. The default at
true vertices gives a total function without a nonempty-level assumption. -/
def tag : P.X → ℤ × Set V × ℤ
  | .inl _ => (0, ∅, 0)
  | .inr m => m.val

theorem positive_mark (hp : 0 < P.R p) : ∃ m : P.Mark, p = .inr m := by
  cases p with
  | inl => exact (lt_irrefl 0 hp).elim
  | inr m => exact ⟨m, rfl⟩

/-- The count is for all incidences and hence also bounds the
number using any one chosen attachment point. -/
theorem count (x : V) (r : ℝ) (hr : 0 < r) :
    {p | x ∈ P.cell p ∧ P.R p = r}.ncard ≤ perScale k a := by
  by_cases dyad : ∃ z : ℤ, r = (2 : ℝ)^z
  · obtain ⟨z, rfl⟩ := dyad
    let cells := (P.cover z).cells.filter (fun C => x ∈ C)
    let f := fun C => (P.row z C).image (fun j => (z, C, j))
    let S := cells.biUnion f
    have hc : S.card ≤ perScale k a := by
      unfold perScale
      apply le_trans _ (Nat.mul_le_mul_right _ ((P.cover z).many x))
      apply card_biUnion_le_card_mul
      intro C _
      exact card_image_le.trans (indices_count _ _ _ _ _)
    rw [← Set.ncard_coe_finset] at hc
    apply le_trans _ hc
    refine Set.ncard_le_ncard_of_injOn P.tag ?_ ?_ S.finite_toSet
    · rintro p ⟨hp, he⟩
      obtain ⟨m, rfl⟩ := P.positive_mark (hr.trans_eq he.symm)
      have e : m.val.1 = z :=
        (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective he
      subst z
      exact mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨(P.mark_mem m).1, hp⟩,
        mem_image_of_mem _ (P.mark_mem m).2⟩
    · rintro p ⟨_, hp⟩ q ⟨_, hq⟩ eq
      obtain ⟨m, rfl⟩ := P.positive_mark (hr.trans_eq hp.symm)
      obtain ⟨n, rfl⟩ := P.positive_mark (hr.trans_eq hq.symm)
      exact congrArg Sum.inr (Subtype.ext eq)
  · have empty : {p | x ∈ P.cell p ∧ P.R p = r} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨_, hp⟩
      obtain ⟨m, rfl⟩ := P.positive_mark (hr.trans_eq hp.symm)
      exact dyad ⟨m.val.1, hp.symm⟩
    rw [empty, Set.ncard_empty]
    exact Nat.zero_le _

/-- The level of any marker is far from that of every incident
true point, since the height is Lipschitz on true vertices. -/
theorem offset [Fintype V] (hx : x ∈ P.cell p) :
    90 * coverBound k * P.R p ≤ |P.H p - h x| ∧
      |P.H p - h x| ≤ 210 * coverBound k * P.R p := by
  cases p with
  | inl v =>
    change x = v at hx
    subst v
    simp [R, H]
  | inr m =>
    let q : P.X := .inr m
    have motion : |h x - h (P.foot q)| ≤ coverBound k * P.R q :=
      (P.lip _ _).trans (P.incident (p := q) hx)
    have marks : 98 * coverBound k * P.R q ≤ |P.H q - h (P.foot q)| ∧
        |P.H q - h (P.foot q)| ≤ 202 * coverBound k * P.R q :=
      (indices_spec (P.mark_mem m).2).2
    have nonneg : 0 ≤ (coverBound k : ℝ) * P.R q := P.stem_nonneg _
    change 90 * coverBound k * P.R q ≤ |P.H q - h x| ∧
      |P.H q - h x| ≤ 210 * coverBound k * P.R q
    constructor
    · linarith only [motion, nonneg, marks.1, abs_sub_le (P.H q) (h x) (h (P.foot q))]
    · rw [abs_sub_comm] at motion
      linarith only [motion, nonneg, marks.2, abs_sub_le (P.H q) (h (P.foot q)) (h x)]

#print axioms same_cell
#print axioms two_marks
#print axioms apart
#print axioms positive_mark
#print axioms count
#print axioms offset

end GNRS.Width.Display
