import Proofs.Combinatorics.GNRSColumnRotate

/-!
# Ordered supports of point distances

We prove the support lemma of the pinned `ordered.tex`, lines 44–131,
on a given noncrossing contour. Take the minimum of the capped band
distance between the current column and the target in the order cut at
the source. This also works on the source column itself, where the
height lower bound is attained. Compatibility at a switch uses
`Contour.collision`. The result holds for any finite nonnegative cap,
so taking it to be the target distance gives exact contact there.
-/

noncomputable section
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Links

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} (D : R.Contour) (I : Set ℝ) (a b : R.Index) (h B : ℝ)

/-- Inclusive interval in the order cut at a. On the return arc
numerical ranks decrease toward b. -/
def Between (i j : R.Index) : Prop :=
  (D.pos a i ≤ D.pos a j ∧ D.pos a j ≤ D.pos a b) ∨
  (D.pos a b ≤ D.pos a j ∧ D.pos a j ≤ D.pos a i)

lemma own (i : R.Index) : D.Between a b i i := by
  unfold Between
  omega

/-- Running minimum toward the target b at a specified height. -/
def support (i : R.Index) (t : ℝ) : ℝ :=
  ⨅ j : {j // D.Between a b i j}, D.links.capped I a h B j.val t

variable {I a b h B} {p q i j : R.Index} {s t : ℝ}

lemma support_le (ij : D.Between a b i j) :
    D.support I a b h B i t ≤ D.links.capped I a h B j t :=
  Finite.ciInf_le (fun k : {z // D.Between a b i z} =>
    D.links.capped I a h B k.val t) ⟨j, ij⟩

lemma le_support (test : ∀ j, D.Between a b i j → s ≤ D.links.capped I a h B j t) :
    s ≤ D.support I a b h B i t := by
  have : Nonempty {j // D.Between a b i j} := ⟨i, D.own _ _ _⟩
  exact le_ciInf fun j => test j.val j.property

/-- Every point is dominated by its own distance value. -/
theorem dominated : D.support I a b h B i t ≤ D.links.capped I a h B i t :=
  D.support_le (D.own a b i)

/-- The source column is a minimum at each height. -/
theorem bottom (ha : h ∈ I) (ht : t ∈ I) :
    D.support I a b h B a t ≤ D.support I a b h B i t :=
  D.le_support fun _ _ => D.dominated.trans (source_min ha ht)

/-- The minimum is zero at the actual source. -/
theorem at_source (ha : h ∈ I) (cap : 0 ≤ B) :
    D.support I a b h B a h = 0 := by
  refine le_antisymm (D.dominated.trans ((Travel.start ha).bounds _)) ?_
  exact D.le_support fun _ _ => le_capped cap fun _ p => (abs_nonneg _).trans p.height

/-- On the target column the interval is a singleton. -/
theorem at_target : D.support I a b h B b t = D.links.capped I a h B b t := by
  refine le_antisymm D.dominated (D.le_support ?_)
  intro j hj
  unfold Between at hj
  have eq : j = b := D.unique a (by omega)
  rw [eq]

/-- Both arcs increase toward the target as the interval shrinks. -/
theorem ordered (ij : D.Between a b i j) :
    D.support I a b h B i t ≤ D.support I a b h B j t := by
  refine D.le_support fun k jk => D.support_le ?_
  unfold Between at *
  omega

lemma shift (ht : t ∈ I) :
    D.support I a b h B i t - |t-s| ≤ D.support I a b h B i s := by
  refine D.le_support fun j ij => ?_
  exact (sub_le_sub (D.support_le ij) le_rfl).trans (capped_step ht)

/-- Finite minima preserve the vertical slope bound. -/
theorem vertical (ht : t ∈ I) (hs : s ∈ I) :
    |D.support I a b h B i t - D.support I a b h B i s| ≤ |t-s| := by
  apply abs_sub_le_iff.mpr
  exact ⟨sub_le_comm.mp (D.shift ht), by rw [abs_sub_comm t]; exact sub_le_comm.mp (D.shift hs)⟩

/-- Every extra column in the second interval is between the switch
endpoints and hence costs at least their common distance value. -/
lemma switch_le (ht : t ∈ I) (sw : D.links.Switch p q t) :
    D.support I a b h B p t ≤ D.support I a b h B q t := by
  refine D.le_support fun j hj => ?_
  by_cases inside : D.Between a b p j
  · exact D.support_le inside
  refine D.dominated.trans ?_
  unfold Between at hj inside
  rcases le_total (D.pos a p) (D.pos a q) with h | h
  · exact D.collision ht sw (by omega) (by omega)
  · rw [capped_switch sw]
    exact D.collision ht (D.links.reverse_switch sw) (by omega) (by omega)

/-- The ordered support respects every allowed switch in the band. -/
theorem compatible (ht : t ∈ I) (sw : D.links.Switch p q t) :
    D.support I a b h B p t = D.support I a b h B q t :=
  le_antisymm (D.switch_le ht sw) (D.switch_le ht (D.links.reverse_switch sw))

/-- Domination by the intrinsic distance follows from the finite path
bound, whether or not a minimizing path is available. -/
theorem support_path {r : ℝ} (path : D.links.Travel I a h i t r) :
    D.support I a b h B i t ≤ r := D.dominated.trans (path.bounds B)

/-- If the cap equals the uncapped distance at the target, the
support takes exactly that value. This includes distance zero. -/
theorem contact (least : IsLeast {r | D.links.Travel I a h b t r} B) :
    D.support I a b h B b t = B := by
  rw [D.at_target]
  exact le_antisymm (D.links.capped_le ..) (le_capped le_rfl fun _ h => least.2 h)

#print axioms own
#print axioms support_le
#print axioms le_support
#print axioms dominated
#print axioms bottom
#print axioms at_source
#print axioms at_target
#print axioms ordered
#print axioms shift
#print axioms vertical
#print axioms switch_le
#print axioms compatible
#print axioms support_path
#print axioms contact

end GNRS.Column.Root.Contour
