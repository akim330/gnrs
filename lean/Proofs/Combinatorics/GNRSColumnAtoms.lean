import Proofs.Combinatorics.GNRSColumnClosedBall

/-!
# A global source and sign for each interpolation name

A name records the ancestor component, not the column on which the
atom was selected. Use one representative of that component to define
the intercept at the source. Prefix equality makes the result valid
on every descendant and across all later reuses of the same atom.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Links Interpolation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ}
  {S : Region D I} {i j : R.Index} {s t r : ℝ}

variable (A : Data S.Point) {n m : ℕ}

/-- A finite list containing all names used in this component,
independent of the table and of its mesh. -/
theorem finite_names [Fintype V] :
    ∃ L : Set (Interpolation.Name × Set R.Index), L.Finite ∧
      ∀ {m : ℕ} (hm : 0 < m) (a : Table A m) (x : S.Point), label A hm a x ∈ L := by
  let key := fun c : Key A => ((c.1.1.val,c.1.2),c.2)
  refine ⟨Set.range key, Set.finite_range _, ?_⟩
  intro m hm a x
  let d := pick (chain A hm a x.col) (depth A x.col) x
  have le : d.1 ≤ limit A := (picked _ _ _).1.trans (bound A x.col)
  exact ⟨((⟨d.1,Nat.lt_succ_of_le le⟩, d.2), S.node (threshold A d.1) x.col),rfl⟩

/-- The geometric location is fixed before any sampling. -/
def source (c : Interpolation.Name × Set R.Index) : S.Point :=
  S.mid (S.portals (threshold A c.1.1) c.2 c.1.2.1)

/-- A lower envelope has negative distance sign. -/
def sign (d : Interpolation.Name) : ℝ := if d.2.2 = 2 then -1 else 1

lemma sign_cases (d : Interpolation.Name) : sign d = -1 ∨ sign d = 1 := by
  unfold sign
  split <;> simp

/-- At the source the distance term vanishes. Any representative of the
named component gives the same intercept for all used names. -/
def intercept (hm : 0 < m) (a : Table A m) (c : Interpolation.Name × Set R.Index) :=
  let i := if h : c.2.Nonempty then h.choose else S.u
  atom (chain A hm a i) c.1 (source A c)

variable {A}
lemma atom_agree {U W : ℕ → A.Node} {d : Interpolation.Name}
    (share : ∀ j ≤ d.1, U j = W j) (x : S.Point) :
    atom U d x = atom W d x := by
  have old : value U (d.1-1) = value W (d.1-1) := funext fun y =>
    (prefix_eq (n := d.1-1) (fun j hj => share j (by omega)) y).1
  unfold atom Interpolation.base
  dsimp only
  rw [old, share _ le_rfl]

lemma cone (U : ℕ → A.Node) (d : Interpolation.Name) (x : S.Point) :
    atom U d x = atom U d ((U d.1).k d.2.1) + sign d * dist ((U d.1).k d.2.1) x := by
  obtain ⟨n,i,j⟩ := d
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl | rfl | rfl <;>
    simp [atom,Interpolation.base,sign] <;> ring

/-- The selected value is one signed cone with a global intercept.
The distance here is the intrinsic distance by Wide.exact_dist. -/
theorem formula (hm : 0 < m) (a : Table A m) (x : S.Point) :
    Q A hm a x = intercept A hm a (label A hm a x) +
      sign (label A hm a x).1 * dist (source A (label A hm a x)) x := by
  let U := chain A hm a x.col
  let d := pick U (depth A x.col) x
  let C := S.node (threshold A d.1) x.col
  have le : threshold A d.1 ≤ S.b x.col :=
    (increasing A (picked U (depth A x.col) x).1).trans (below A _)
  have nonempty : C.Nonempty := ⟨x.col, high.self le⟩
  have eq : atom U d (source A (d,C)) = atom (chain A hm a nonempty.choose) d (source A (d,C)) :=
    atom_agree (shared hm a nonempty.choose_spec) _
  change Q A hm a x = intercept A hm a (d,C) + sign d * dist (source A (d,C)) x
  have inter : intercept A hm a (d,C) = atom U d (source A (d,C)) := by
    simp only [intercept,dite_eq_left nonempty]
    exact eq.symm
  rw [inter]
  exact (picked U (depth A x.col) x).2.1.trans (cone U d x)

theorem source_here (thin : Thin A) (hm : 0 < m) (a : Table A m)
    (x : S.Point) (here : S.Here x.col) : S.Here (source A (label A hm a x)).col := by
  let d := pick (chain A hm a x.col) (depth A x.col) x
  have le : threshold A d.1 ≤ S.b x.col :=
    (increasing A (picked (chain A hm a x.col) (depth A x.col) x).1).trans (below A _)
  exact S.here_of_low ((S.level here le (thin.dichotomy _) d.2.1).2.trans_le
    ((add_le_add_left le _).trans (S.cap here).le))

#print axioms finite_names
#print axioms sign_cases
#print axioms atom_agree
#print axioms cone
#print axioms formula
#print axioms source_here
end GNRS.Column.Root.Contour.Region
