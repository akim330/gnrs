import Proofs.Combinatorics.GNRSColumnIntrinsic

/-!
# Attainment for the intrinsic band metric

The shortest unrestricted paths in `GNRSColumnChartPaths` can leave a
given band. For the descending-path and secondary tests of the pinned
`main-packing.tex` and `secondary.tex`, we instead delete repeated
columns *within a band*. In the minimization, every switch must be in
the intersection of its old compact switch set with the closed band.
The proof permits disconnected bands and free column tails.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Links} {I J : Set ℝ} {i j k : R.Index} {x y z t a b : ℝ}

namespace Links

/-- A path remains available in every larger band. -/
theorem Travel.enlarge (p : D.Travel J i x j t a) (sub : J ⊆ I) :
    D.Travel I i x j t a := by
  induction p with
  | start hx => exact .start (sub hx)
  | vertical _ ht ih => exact .vertical ih (sub ht)
  | cross _ e ih => exact .cross ih e

/-- Paths with no repeated switch column, recorded by terminal point,
allowed columns, initial column, first switch height, and the remaining
length. In the zero-switch case the height is the terminal height. -/
inductive BandWord (D : R.Links) (I : Set ℝ) (j : R.Index) (t : ℝ) :
    Finset R.Index → R.Index → ℝ → ℝ → Prop
  | stop {A : Finset R.Index} (mem : j ∈ A) : BandWord D I j t A j t 0
  | via {A : Finset R.Index} {i k : R.Index} {y z b : ℝ}
      (mem : i ∈ A) (sw : D.Switch i k y ∧ y ∈ I)
      (tail : BandWord D I j t (A.erase i) k z b) :
      BandWord D I j t A i y (|z - y| + b)

namespace BandWord
variable {A B : Finset R.Index}

lemma mem (p : D.BandWord I j t A i y a) : i ∈ A := by
  cases p with
  | stop h => exact h
  | via h _ _ => exact h

lemma mono (p : D.BandWord I j t A i y a) (h : A ⊆ B) : D.BandWord I j t B i y a := by
  induction p generalizing B with
  | stop m => exact .stop (h m)
  | via m sw _ ih => exact .via (h m) sw (ih (erase_subset_erase _ h))

/-- Prepend the first vertical segment to an admissible simple word. -/
lemma travel (p : D.BandWord I j t A i y a) (hx : x ∈ I) (ht : t ∈ I) :
    D.Travel I i x j t (|y - x| + a) := by
  induction p generalizing x with
  | stop =>
    simpa using (Travel.vertical (D := D) (a := j) (.start hx) ht)
  | @via A i k y z b _ sw _ ih =>
    have first := (Travel.vertical (D := D) (a := i) (.start hx) sw.2).cross sw.1
    simpa using first.join (ih sw.2)

/-- Either the word avoids k or a suffix starts on k. In the latter
case the direct vertical distance to that suffix is no larger than the
discarded travel. -/
lemma cut (p : D.BandWord I j t A i y a) (k : R.Index) :
    D.BandWord I j t (A.erase k) i y a ∨
      ∃ z b, D.BandWord I j t A k z b ∧ |z - y| + b ≤ a := by
  induction p with
  | @stop A m =>
    by_cases eq : j = k
    · subst k
      exact .inr ⟨_, _, .stop m, by simp⟩
    exact .inl (.stop (mem_erase.mpr ⟨eq, m⟩))
  | @via A i c y z b m sw tail ih =>
    by_cases eq : i = k
    · subst k
      exact .inr ⟨_, _, .via m sw tail, by simp⟩
    rcases ih with avoids | ⟨w, a, h, cost⟩
    · rw [erase_right_comm] at avoids
      exact .inl (.via (mem_erase.mpr ⟨eq, m⟩) sw avoids)
    · exact .inr ⟨w, a, h.mono (erase_subset _ _), by linarith only [cost, abs_sub_le w z y]⟩

variable [Fintype V]

/-- Normalize a path by prepending it to a suffix. When the starting
column is repeated, a single vertical motion to its later visit costs
no more than the discarded prefix and stays within the band. -/
lemma prepend (r : D.Travel I i x k z a) (p : D.BandWord I j t univ k y b) :
    ∃ h c, D.BandWord I j t univ i h c ∧ |h-x| + c ≤ a + (|y-z| + b) := by
  induction r generalizing y b with
  | start => exact ⟨y,b,p,by simp⟩
  | @vertical i s z a _ _ ih =>
    obtain ⟨u,c,w,bound⟩ := ih p
    exact ⟨u,c,w,by linarith only [bound,abs_sub_le y z s]⟩
  | @cross i k z a pre sw ih =>
    rcases p.cut i with avoids | ⟨w,c,q,cost⟩
    · obtain ⟨u,d,v,bd⟩ := ih (BandWord.via (mem_univ _) ⟨sw,pre.finish⟩ avoids)
      exact ⟨u,d,v,by simpa using bd⟩
    · obtain ⟨u,d,v,bd⟩ := ih q
      exact ⟨u,d,v,by linarith only [bd,cost,abs_sub_le w y z]⟩

lemma simplify (r : D.Travel I i x j t a) :
    ∃ h c, D.BandWord I j t univ i h c ∧ |h-x| + c ≤ a := by
  simpa using prepend r (BandWord.stop (t := t) (mem_univ j))

/-- Compactness of the feasible first-switch data. Each additional
switch is a continuous image of a product of two compact sets.
The union is finite because the next column has finitely many choices. -/
theorem compact (closed : IsClosed I) (D : R.Links) (j : R.Index) (t : ℝ) (A : Finset R.Index) (i : R.Index) :
    IsCompact {p : ℝ × ℝ | D.BandWord I j t A i p.1 p.2} := by
  induction A using Finset.strongInductionOn generalizing i with
  | _ A ih =>
    by_cases mem : i ∈ A
    · let f (p : ℝ × ℝ × ℝ) := (p.1, |p.2.1 - p.1| + p.2.2)
      have cont : Continuous f := by unfold f; fun_prop
      have eq : {p : ℝ × ℝ | D.BandWord I j t A i p.1 p.2} =
          {p | i = j ∧ p = (t, 0)} ∪
            ⋃ k : R.Index, f '' (({y | D.Switch i k y} ∩ I) ×ˢ
              {p : ℝ × ℝ | D.BandWord I j t (A.erase i) k p.1 p.2}) := by
        ext ⟨y,a⟩
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_image]
        constructor
        · intro h
          cases h with
          | stop => exact .inl ⟨rfl, rfl⟩
          | @via _ _ k _ z b _ sw tail =>
            exact .inr ⟨k, (y,z,b), ⟨sw, tail⟩, rfl⟩
        · rintro (⟨rfl, eq⟩ | ⟨k, ⟨u,z,b⟩, ⟨sw, tail⟩, eq⟩)
          · cases eq
            exact .stop mem
          · cases eq
            exact .via mem sw tail
      rw [eq]
      refine IsCompact.union ?_ (isCompact_iUnion fun k =>
        (((D.compact_switch i k).inter_right closed).prod (ih _ (erase_ssubset mem) k)).image cont)
      by_cases e : i = j <;> simp [e]
    · have empty : {p : ℝ × ℝ | D.BandWord I j t A i p.1 p.2} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => mem (BandWord.mem h)
      rw [empty]
      exact isCompact_empty

end BandWord

variable [Fintype V]

/-- A real route no longer than the cap guarantees that the capped
distance is realized. No assertion is made across distinct components. -/
theorem Travel.shortest (p : D.Travel I i x j t a) (closed : IsClosed I)
    {B : ℝ} (cap : a ≤ B) : D.Travel I i x j t (D.capped I i x B j t) := by
  obtain ⟨u,b,w,small⟩ := BandWord.simplify p
  let cost (z : ℝ × ℝ) := |z.1 - x| + z.2
  have cont : Continuous cost := by unfold cost; fun_prop
  obtain ⟨⟨y,c⟩,h,least⟩ := (BandWord.compact closed D j t univ i).exists_isMinOn
    ⟨(u,b), w⟩ cont.continuousOn
  have path := BandWord.travel h p.back.finish p.finish
  have eq : D.capped I i x B j t = cost (y,c) := by
    refine le_antisymm (path.bounds B) (le_capped
      ((least (a := (u,b)) w).trans (small.trans cap)) ?_)
    intro a r
    obtain ⟨z,d,v,hd⟩ := BandWord.simplify r
    exact (least (a := (z,d)) v).trans hd
  rw [eq]
  exact path

end Links

/-- Attainment at all pairs of points in the chosen component. -/
theorem Contour.Region.Wide.shortest [Fintype V] {C : R.Contour} {S : Contour.Region C I}
    (wide : S.Wide) (closed : IsClosed I) (u v : S.Point) (hu : S.Here u.col)
    (hv : S.Here v.col) : C.links.Travel I u.col u.ht v.col v.ht (dist u v) := by
  obtain ⟨_,cap,path⟩ := wide u v hu hv
  exact path.shortest closed cap

#print axioms Links.Travel.enlarge
#print axioms Links.BandWord.mem
#print axioms Links.BandWord.mono
#print axioms Links.BandWord.travel
#print axioms Links.BandWord.cut
#print axioms Links.BandWord.prepend
#print axioms Links.BandWord.simplify
#print axioms Links.BandWord.compact
#print axioms Links.Travel.shortest
#print axioms Contour.Region.Wide.shortest

end GNRS.Column.Root
