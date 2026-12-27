import Proofs.Combinatorics.GNRSColumnGeometryArcOrder
import Proofs.Combinatorics.GNRSColumnGeometryCross
import Proofs.Combinatorics.GNRSColumnGeometryFold
import Proofs.Combinatorics.GNRSColumnRootedMinor

/-!
# Separating the marks at a contracted edge

For an edge xy whose removal leaves a two-connected remainder,
the old x and y incidences cannot alternate in the rotation of the
merged vertex. Disjoint diagonal paths are impossible by flatness.
In their absence the four-terminal minor gives a forbidden K₃,₃.
Three shared neighbors would instead give K₅. The resulting arc
order controls even the two copies of a shared incidence.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Fold
open SimpleGraph Trace Spin

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Set V}
  {x y i j a b c d p : V}

/-- Directions at the first endpoint besides the internal edge. -/
def marks (G : SimpleGraph V) (x y : V) := {i | i ≠ y ∧ G.Adj x i}

omit [Fintype V] in
lemma mark_left (ne : x ≠ y) (h : i ∈ marks G x y) : (folded G x y).Adj x i :=
  old h.2 ne h.1

omit [Fintype V] in
lemma mark_right (ne : x ≠ y) (h : i ∈ marks G y x) : (folded G x y).Adj x i :=
  ⟨ne,h.2.ne.symm,h.1.symm,.inr (.inl ⟨rfl,h.2⟩)⟩

/-- This is the point at which both minor exclusions constrain the
choice of local rotation. -/
theorem marked (sup : Supported G S) (ex : TwoExcluded G) (xy : G.Adj x y)
    (two : Robust G (S \ {x,y}) 2) :
    Marks (folded G x y) x (marks G x y) (marks G y x) := by
  have loc {i : V} (hi : i ∈ marks G x y) : i ∈ S \ {x,y} :=
    ⟨sup hi.2.symm,by simp [hi.2.ne.symm,hi.1]⟩
  have loc' {i : V} (hi : i ∈ marks G y x) : i ∈ S \ {x,y} :=
    ⟨sup hi.2.symm,by simp [hi.1,hi.2.ne.symm]⟩
  have hx : x ∉ S \ {x,y} := by simp
  have hy : y ∉ S \ {x,y} := by simp
  have map (i : V) (hi : i ∈ S \ {x,y}) (j : V) (hj : j ∈ S \ {x,y})
      (e : G.Adj i j) : (folded G x y).Adj i j :=
    old e (fun h => hi.2 (.inr h)) (fun h => hj.2 (.inr h))
  have l : ∀ i ∈ marks G x y, (folded G x y).Adj x i := fun _ => mark_left xy.ne
  have r : ∀ i ∈ marks G y x, (folded G x y).Adj x i := fun _ => mark_right xy.ne
  refine ⟨l,r,?_,?_,?_⟩
  · intro i hi j hj k hk
    exact fun ij ik jk => no_shared_three ex xy hx hy two (loc hi.1) (loc hj.1) (loc hk.1)
      ij ik jk hi.1.2 hj.1.2 hk.1.2 hi.2.2 hj.2.2 hk.2.2
  · intro D a b c d ha hb hc hd ab bc cd
    exact no_alternating ex xy hx hy two (loc ha) (loc' hb) (loc hc) (loc' hd)
      (ne_of_apply_ne _ ab.ne) (ne_of_apply_ne _ (ab.trans bc).ne)
      (ne_of_apply_ne _ (ab.trans (bc.trans cd)).ne) (ne_of_apply_ne _ bc.ne)
      (ne_of_apply_ne _ (bc.trans cd).ne) (ne_of_apply_ne _ cd.ne) ha.2 hb.2 hc.2 hd.2
      (D.no_pair hx map (l _ ha) (r _ hb) (l _ hc) (r _ hd) ab bc cd)
  · intro D a b c d ha hb hc hd ab bc cd
    exact no_alternating ex xy.symm hy hx two (loc' ha) (loc hb) (loc' hc) (loc hd)
      (ne_of_apply_ne _ ab.ne) (ne_of_apply_ne _ (ab.trans bc).ne)
      (ne_of_apply_ne _ (ab.trans (bc.trans cd)).ne) (ne_of_apply_ne _ bc.ne)
      (ne_of_apply_ne _ (bc.trans cd).ne) (ne_of_apply_ne _ cd.ne) ha.2 hb.2 hc.2 hd.2
      (D.no_pair hx map (r _ ha) (l _ hb) (r _ hc) (l _ hd) ab bc cd)

/-- A possible common neighbor at the cut contributes the opposite
sign from an ordinary mark. -/
def direction (p i : V) : ℤ := if i = p then -1 else 1

/-- Orders normalized at the merged vertex and at its neighbors. -/
structure Layout (G : SimpleGraph V) (x y : V) where
  D : Rotation (folded G x y)
  pivot : V
  compare : ∀ i ∈ marks G x y, ∀ j ∈ marks G y x, i ≠ j →
    sign (D.rank x i) (D.rank x j) = direction pivot j
  early : ∀ i ∈ marks G y x, ∀ j ∈ marks G y x, i = pivot → i ≠ j →
    D.rank x i < D.rank x j
  normal : ∀ i, i ∉ ({x,y} : Set V) → ∀ j, D.rank i x ≤ D.rank i j

/-- Obtain all comparisons needed to split the merged vertex. -/
theorem arranged (sup : Supported G S) (ex : TwoExcluded G) (xy : G.Adj x y)
    (two : Robust G (S \ {x,y}) 2) (D : Rotation (folded G x y)) :
    Nonempty (Layout G x y) := by
  obtain ⟨E,p,ordered,_,first⟩ := (marked sup ex xy two).arrange D
  let t (i : V) := if i = x then 0 else E.rank i x
  have same (i : V) : (E.shift t).rank x i = E.rank x i := by
    change Spin.shift (E.rank x) (t x) i = _
    simp [Spin.shift,t]
  have p_ne (h : p ∈ marks G x y ∨ p ∈ marks G y x) : p ≠ x :=
    fun e => h.elim (fun m => m.2.ne e.symm) (fun m => m.1 e)
  refine ⟨⟨E.shift t,p,?_,?_,?_⟩⟩
  · intro i hi j hj ne
    have ei := mark_left xy.ne hi
    have ej := mark_right xy.ne hj
    rw [same,same,direction]
    by_cases jp : j = p
    · subst j
      rw [ite_eq_left rfl,sign_gt ((first i ei ne).resolve_right (p_ne (.inr hj)))]
    rw [ite_eq_right jp]
    apply sign_lt
    by_cases ip : i = p
    · subst i
      exact (first j ej jp).resolve_right (p_ne (.inl hi))
    exact lt_of_le_of_ne (ordered i hi j hj ip jp) (fun e => ne (E.inj x ei ej e))
  · rintro i hi j hj rfl ne
    rw [same,same]
    exact (first j (mark_right xy.ne hj) ne.symm).resolve_right (p_ne (.inr hi))
  · intro i hi j
    have ne : i ≠ x := fun e => hi (.inl e)
    change Spin.shift (E.rank i) (t i) x ≤ Spin.shift (E.rank i) (t i) j
    rw [show t i = E.rank i x from ite_eq_right ne]
    exact shift_first _ _ _

#print axioms mark_left
#print axioms mark_right
#print axioms marked
#print axioms arranged

end GNRS.Column.Fold
