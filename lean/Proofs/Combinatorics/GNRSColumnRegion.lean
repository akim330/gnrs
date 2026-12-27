import Proofs.Combinatorics.GNRSColumnGeometryPortal
import Proofs.Combinatorics.GNRSColumnFresh

/-!
# A component of an intrinsic band

Choose the cap above all reachable midpoint distances with room
for one band width. This gives a pseudometric on representatives,
including representatives outside the chosen component. The layer
construction only tests reachable points.
-/

noncomputable section
namespace GNRS.Column.Root.Contour
open SimpleGraph Links

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ}

/-- One source column at midheight and a sufficiently large cap. -/
structure Region (D : R.Contour) (I : Set ℝ) where
  u : R.Index
  m : ℝ
  a : ℝ
  B : ℝ
  band : D.Band I u m m a B
  room : a < B
  large : ∀ i r, D.links.Travel I u m i m r → D.radial I u m m B i + a < B

/-- Finitely many columns allow one common cap, regardless of the
number of possible paths and switch heights. -/
theorem region_exists [Fintype V] (D : R.Contour) {m a : ℝ} (u : R.Index)
    (pos : 0 < a) (mid : m ∈ I) (width : ∀ t ∈ I, |m-t| ≤ a/2) :
    ∃ S : Region D I, S.u = u ∧ S.m = m ∧ S.a = a := by
  classical
  have possible (i : R.Index) :
      ∃ r, (∃ s, D.links.Travel I u m i m s) → D.links.Travel I u m i m r := by
    by_cases h : ∃ s, D.links.Travel I u m i m s
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    exact ⟨0, fun z => (h z).elim⟩
  choose f route using possible
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  let B := max b 0 + a + 1
  have large (i : R.Index) (r : ℝ) (p : D.links.Travel I u m i m r) :
      D.radial I u m m B i + a < B := by
    have h : f i ≤ max b 0 := (hb (Set.mem_range_self i)).trans (le_max_left _ _)
    have h' := (route i ⟨r,p⟩).bounds B
    unfold radial
    unfold B at *
    linarith only [h, h']
  exact ⟨⟨u,m,a,B,⟨pos,mid,mid,width⟩,by unfold B; linarith [le_max_right b 0],large⟩,
    rfl,rfl,rfl⟩

namespace Region
variable (S : Region D I)

/-- Keep the column index at a switch, using zero pseudodistance. -/
structure Point (S : Region D I) where
  col : R.Index
  ht : ℝ
  mem : ht ∈ I

/-- Intrinsic distance before taking the metric quotient. -/
def gap (x y : S.Point) := D.links.capped I x.col x.ht S.B y.col y.ht

lemma nonneg (x y : S.Point) : 0 ≤ S.gap x y :=
  le_capped (S.band.pos.trans S.room).le fun _ p => (abs_nonneg _).trans p.height

lemma triangle (x y z : S.Point) : S.gap x z ≤ S.gap x y + S.gap y z := by
  have cap : S.gap x z ≤ S.B := D.links.capped_le ..
  rw [← sub_le_iff_le_add]
  refine le_capped ((sub_le_self _ (S.nonneg _ _)).trans cap) fun r p => ?_
  rw [sub_le_comm]
  refine le_capped ((sub_le_self _ ((abs_nonneg _).trans p.height)).trans cap) fun s q => ?_
  rw [sub_le_iff_le_add']
  exact (p.join q).bounds S.B

instance : PseudoMetricSpace S.Point where
  dist := S.gap
  dist_self x := le_antisymm ((Travel.start x.mem).bounds _) (S.nonneg x x)
  dist_comm x y := le_antisymm
    (le_capped (D.links.capped_le ..) fun _ p => p.back.bounds _)
    (le_capped (D.links.capped_le ..) fun _ p => p.back.bounds _)
  dist_triangle := S.triangle

/-- The height used for the layer tests on an entire column. -/
def mid (i : R.Index) : S.Point := ⟨i, S.m, S.band.mid⟩

def b (i : R.Index) := D.radial I S.u S.m S.m S.B i

lemma radial_dist (i : R.Index) : S.b i = dist (S.mid S.u) (S.mid i) := rfl

/-- The chosen component, described at midheight. -/
def Here (i : R.Index) := ∃ r, D.links.Travel I S.u S.m i S.m r

lemma cap {i : R.Index} (h : S.Here i) : S.b i + S.a < S.B := by
  obtain ⟨r,p⟩ := h
  exact S.large i r p

lemma short_path {i : R.Index} (h : S.Here i) :
    ∃ r, D.links.Travel I S.u S.m i S.m r ∧ r < S.b i + S.a := by
  have low : S.b i < S.b i + S.a := lt_add_of_pos_right _ S.band.pos
  unfold b radial Links.capped at low
  obtain ⟨r, er, hr⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) low
  rcases er with cap | p
  · exact ((S.cap h).not_ge (cap.symm.le.trans hr.le)).elim
  exact ⟨r,p,hr⟩

lemma vertical (x : S.Point) : dist (S.mid x.col) x ≤ S.a/2 := by
  have p := Travel.vertical (D := D.links) (a := x.col) (.start S.band.mid) x.mem
  refine (p.bounds S.B).trans ?_
  rw [zero_add, abs_sub_comm]
  exact S.band.width _ x.mem

lemma radial_lower (x : S.Point) : S.b x.col - S.a/2 ≤ dist (S.mid S.u) x := by
  rw [S.radial_dist]
  linarith only [dist_triangle_right (S.mid S.u) (S.mid x.col) x, S.vertical x]

#print axioms region_exists
#print axioms nonneg
#print axioms triangle
#print axioms radial_dist
#print axioms cap
#print axioms short_path
#print axioms vertical
#print axioms radial_lower
end Region
end GNRS.Column.Root.Contour
