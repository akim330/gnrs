import Proofs.Combinatorics.GNRSColumnSeparationIncrement

/-!
# Actual cell keys and the main activation coins

Each coin is indexed by the set of columns of a whole radial cell.
There is no choice of a preferred vertex in the index. Two occupants
of the same cell therefore always read the same coin, including at a
layer boundary. A pair in the scale bin reads two distinct coins.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Links.Schedule Separation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r δ : ℝ} {x y : V}
  {I : Set ℝ} {S T : D.Region I} {n : ℕ} {j : Fin (n+1)} {i k : R.Index}
  {c : Set R.Index → Bool} {C : Set R.Index}

namespace Region

/-- Half-open radial cell at the shifted tiling of width δ. -/
def radialKey (S : D.Region I) (δ : ℝ) (j : Fin (n+1)) (i : R.Index) :=
  S.cell (Tiling.low δ j (S.b i)) δ i

lemma radialKey.self (hδ : 0 < δ) : i ∈ S.radialKey δ j i :=
  cell.self ((Tiling.index_iff hδ j (S.b i) _).mp rfl)

/-- The new representative selects the same half-open level, and
connectedness in that level identifies the two keys. -/
theorem radialKey.eq (hδ : 0 < δ) (h : k ∈ S.radialKey δ j i) :
    S.radialKey δ j i = S.radialKey δ j k := by
  have same := (Tiling.index_iff hδ j (S.b k) (Tiling.index δ j (S.b i))).mpr
    (cell.layer h)
  unfold radialKey Tiling.low
  rw [same]
  exact cell.eq h

/-- Padded columns result from avoiding the two sides of a grid edge. -/
lemma radialKey.padded (hδ : 0 < δ)
    (avoid : ¬ Boundary (Tiling.step δ n) (S.b i) (δ/50) j) :
    S.padded (Tiling.low δ j (S.b i)) δ (δ/50) i := by
  have l := (Tiling.inside hδ avoid (t := S.b i - δ/50)
    (by rw [sub_sub_cancel_left,abs_neg]; exact (abs_of_pos (by positivity)).le)).1
  have u := (Tiling.inside hδ avoid (t := S.b i + δ/50)
    (by rw [add_sub_cancel_left]; exact (abs_of_pos (by positivity)).le)).2.1
  constructor <;> linarith only [l,u]

/-- The actual main-cell width is a thousandth of the current scale. -/
abbrev mainKey (S : D.Region I) (r : ℝ) (j : Fin (n+1)) (i : R.Index) :=
  S.radialKey (r/1000) j i


/-- The presence of a single old-name ball suffices to make a cell
available, before reading the activation coins. -/
def Available (S : D.Region I) (F : R.Duo) (r : ℝ) (j : Fin (n+1)) (C : Set R.Index) :=
  ∃ x : V, (Links.Schedule.point R x).2 ∈ I ∧ S.Here (.inl x) ∧ D.links.Together F x (5*r) ∧
    C = S.mainKey r j (.inl x)

/-- Kept cell indices in a single broad component. -/
abbrev Active (S : D.Region I) (F : R.Duo) (r : ℝ) (j : Fin (n+1))
    (c : Set R.Index → Bool) :=
  {C : Set R.Index // S.Available F r j C ∧ c C = true}

/-- A cell proposed at a given column is uniquely identified. -/
lemma Available.identify (h : S.Available F r j C) (hr : 0 < r) (mem : i ∈ C) :
    C = S.mainKey r j i := by
  obtain ⟨x,_,_,_,rfl⟩ := h
  exact radialKey.eq (by positivity) mem

/-- An expression of the same activation test from the two local
perspectives of the cell and a given eligible endpoint. -/
theorem covered (hr : 0 < r) (hx : (Links.Schedule.point R x).2 ∈ I)
    (here : S.Here (.inl x)) (same : D.links.Together F x (5*r))
    (keep : c (S.mainKey r j (.inl x)) = true) :
    ∃ b : S.Active F r j c, Sum.inl x ∈ b.val :=
  ⟨⟨_,⟨x,hx,here,same,rfl⟩,keep⟩,radialKey.self (by positivity)⟩

lemma suppressed (hr : 0 < r) (off : c (S.mainKey r j i) = false)
    (b : S.Active F r j c) : i ∉ b.val := by
  intro h
  have on := b.2.2
  rw [b.2.1.identify hr h,off] at on
  exact Bool.false_ne_true on

theorem disjoint (hr : 0 < r) (b d : S.Active F r j c) (ne : b ≠ d) :
    Disjoint b.val d.val :=
  Set.disjoint_left.mpr fun _ hb hd => ne (Subtype.ext
    ((b.2.1.identify hr hb).trans (d.2.1.identify hr hd).symm))

end Region

/-- No consistency of the broad origins is required for this inequality.
If both keys were equal they would contain both representatives in the
first origin's layer, contradicting its intrinsic diameter bound. -/
theorem Eligible.distinct_keys [Fintype V] (E : D.Eligible F r x y)
    (wide : S.Wide) (closed : IsClosed I) (width : S.a = r/10^64)
    (hx : (Links.Schedule.point R x).2 ∈ I) (hy : (Links.Schedule.point R y).2 ∈ I) (here : S.Here (.inl x))
    (T : D.Region I) (j : Fin (n+1)) :
    S.mainKey r j (.inl x) ≠ T.mainKey r j (.inl y) := by
  intro eq
  have hr : 0 < r/1000 := div_pos E.pos (by norm_num)
  have mem : Sum.inl y ∈ T.mainKey r j (.inl y) := Region.radialKey.self hr
  rw [← eq] at mem
  have far : r ≤ D.links.metric (Links.Schedule.point R x) (Links.Schedule.point R y) := by
    rw [point,point,D.links.vertex_metric]
    exact E.far
  exact Region.cell.elsewhere (x := vertex S x hx) (y := vertex S y hy) wide closed E.pos
    (by linarith only [E.pos,width]) here (Region.radialKey.self hr) far mem

#print axioms Region.radialKey.self
#print axioms Region.radialKey.eq
#print axioms Region.radialKey.padded
#print axioms Region.Available.identify
#print axioms Region.covered
#print axioms Region.suppressed
#print axioms Region.disjoint
#print axioms Eligible.distinct_keys

end GNRS.Column.Root.Contour
