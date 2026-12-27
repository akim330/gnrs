import Proofs.Combinatorics.GNRSRealGaps

/-!
# Cutting an arbitrary subinterval at all its marks

The endpoints of the subinterval may themselves be unmarked. We store
the times of the finitely many marks on the old edge. Each subinterval
free of internal marks lies in a single new closed edge. The last mark
on its left and first mark on its right exist because all original
vertices are included.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} (T : Tight G) (S : Finset T.Point) {v w : V}

/-- A mark at time `s` has height `T.h v + s`. Thus the image of the
finite mesh under subtraction of `T.h v` contains all the times needed.
Filter out points that lie elsewhere at the same height. -/
def marks (e : G.Adj v w) (up : T.h v < T.h w) : Finset ℝ := by
  classical
  exact (S.image fun x => T.height x - T.h v).filter
    fun s => s ∈ Set.Icc 0 (T.len v w) ∧ T.edge e up s ∈ S

lemma mem_marks (e : G.Adj v w) (up : T.h v < T.h w) (s : ℝ) :
    s ∈ T.marks S e up ↔ s ∈ Set.Icc 0 (T.len v w) ∧ T.edge e up s ∈ S := by
  classical
  rw [marks, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact mem_image.mpr ⟨_, h.2, by rw [T.edge_height e up h.1, add_sub_cancel_left]⟩

/-- Prove a statement on a nonempty closed interval by cutting at any
strictly internal mark. The remaining set of possible cuts strictly
decreases on both sides, even when the endpoints were marked. -/
lemma split_marks (e : G.Adj v w) (up : T.h v < T.h w) (P : ℝ → ℝ → Prop)
    (base : ∀ s t, 0 ≤ s → s < t → t ≤ T.len v w →
      (∀ r ∈ Set.Ioo s t, T.edge e up r ∉ S) → P s t)
    (join : ∀ s r t, 0 ≤ s → s < r → r < t → t ≤ T.len v w → T.edge e up r ∈ S →
      P s r → P r t → P s t) :
    ∀ s t, 0 ≤ s → s < t → t ≤ T.len v w → P s t := by
  classical
  have aux : ∀ A : Finset ℝ, ∀ s t, 0 ≤ s → s < t → t ≤ T.len v w →
      (∀ r ∈ Set.Ioo s t, T.edge e up r ∈ S → r ∈ A) → P s t := by
    intro A
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      intro s t hs hst ht hA
      by_cases h : ∀ r ∈ Set.Ioo s t, T.edge e up r ∉ S
      · exact base s t hs hst ht h
      push Not at h
      obtain ⟨r, hr, hrS⟩ := h
      have cut := ih (A.erase r) (erase_ssubset (hA r hr hrS))
      refine join s r t hs hr.1 hr.2 ht hrS
        (cut s r hs hr.1 (hr.2.le.trans ht) ?_) (cut r t (hs.trans hr.1.le) hr.2 ht ?_)
      · exact fun u hu huS => mem_erase.mpr
          ⟨hu.2.ne, hA u ⟨hu.1, hu.2.trans hr.2⟩ huS⟩
      · exact fun u hu huS => mem_erase.mpr
          ⟨hu.1.ne', hA u ⟨hr.1.trans hu.1, hu.2⟩ huS⟩
  intro s t hs hst ht
  refine aux (T.marks S e up) s t hs hst ht ?_
  intro r hr hrS
  exact (T.mem_marks S e up r).mpr ⟨⟨hs.trans hr.1.le, hr.2.le.trans ht⟩, hrS⟩

/-- Enclose a mark-free open interval by consecutive marked points.
The extreme times are taken on the closed exterior sides so an endpoint
which is already a mark stays fixed. -/
theorem enclosing_gap (hv : ∀ v, Point.vertex (T := T) v ∈ S)
    (e : G.Adj v w) (up : T.h v < T.h w) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T.len v w)
    (free : ∀ r ∈ Set.Ioo s t, T.edge e up r ∉ S) :
    ∃ (x y : S) (a : T.Gap S x y), a.v = v ∧ a.w = w ∧ a.lo ≤ s ∧ t ≤ a.hi := by
  classical
  let A := (T.marks S e up).filter (· ≤ s)
  let B := (T.marks S e up).filter (t ≤ ·)
  have hA : A.Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨(T.mem_marks S e up 0).mpr ⟨⟨le_rfl, (T.pos _ _ e).le⟩, ?_⟩, hs⟩⟩
    rw [T.edge_left e up le_rfl]
    exact hv _
  have hB : B.Nonempty := by
    refine ⟨_, mem_filter.mpr ⟨(T.mem_marks S e up _).mpr ⟨⟨(T.pos _ _ e).le, le_rfl⟩, ?_⟩, ht⟩⟩
    rw [T.edge_right e up le_rfl]
    exact hv _
  let l := A.max' hA
  let r := B.min' hB
  obtain ⟨hl, hls⟩ := mem_filter.mp (A.max'_mem hA)
  obtain ⟨hr, htr⟩ := mem_filter.mp (B.min'_mem hB)
  obtain ⟨hl₀, hlS⟩ := (T.mem_marks S e up l).mp hl
  obtain ⟨hr₀, hrS⟩ := (T.mem_marks S e up r).mp hr
  refine ⟨⟨_, hlS⟩, ⟨_, hrS⟩, ⟨v, w, e, up, l, r, hl₀.1, hls.trans_lt (hst.trans_le htr),
    hr₀.2, rfl, rfl, ?_⟩, rfl, rfl, hls, htr⟩
  intro u hu huS
  have hu' := (T.mem_marks S e up u).mpr
    ⟨⟨hl₀.1.trans hu.1.le, hu.2.le.trans hr₀.2⟩, huS⟩
  have hu₁ : s < u := lt_of_not_ge fun h =>
    hu.1.not_ge (A.le_max' u (mem_filter.mpr ⟨hu', h⟩))
  have hu₂ : u < t := lt_of_not_ge fun h =>
    hu.2.not_ge (B.min'_le u (mem_filter.mpr ⟨hu', h⟩))
  exact free u ⟨hu₁, hu₂⟩ huS

#print axioms mem_marks
#print axioms split_marks
#print axioms enclosing_gap

end GNRS.Trace.Tight
