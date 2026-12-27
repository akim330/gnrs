import Proofs.Combinatorics.GNRSColumnGeometryActive
import Proofs.Combinatorics.GNRSColumnSeparationPacking

/-!
# From a contour of terminal tips to noncrossing switches

The contour data consist only of the order of the leaves of the
enlarged predecessor tree. Descendants of each vertex must form a
block, and paired tips cannot alternate. We prove that the order
supplies the prefix links in the isometric construction and that
*all* switches, including prefix switches, satisfy the noncrossing
condition of `GNRSColumnSeparationPacking`. A terminal chord with
inactive tip then separates active components.

The input order is supplied by `Root.contour_of_excluded` in
`GNRSColumnGeometryPlanar` from the two ordinary minor exclusions.
-/

noncomputable section
namespace GNRS.Column.Root
open SimpleGraph Problem Relation Separation.Packing

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V} (R : Root G l o)

/-- Number the rooted leaves starting at a cut of the circular order.
The cut is chosen between two top-level descendant blocks. -/
structure Contour where
  rank : R.Index → ℕ
  inj : Function.Injective rank
  block : ∀ x a b c, R.Ancestor x (R.base a) → R.Ancestor x (R.base c) →
    rank a < rank b → rank b < rank c → R.Ancestor x (R.base b)
  tips : ∀ a b, rank a < rank b → rank b < rank (R.mate a) →
    ¬ (rank (R.mate b) < rank a ∨ rank (R.mate a) < rank (R.mate b))

namespace Contour
variable {R} (D : R.Contour) {a b c d : R.Index} {x : V}

/-- Adjacent in the linear order, allowing a stationary step. The
root block can be connected without the wraparound edge. -/
def near (a b : R.Index) : Prop :=
  ∀ c, ¬ (D.rank a < D.rank c ∧ D.rank c < D.rank b ∨
    D.rank b < D.rank c ∧ D.rank c < D.rank a)

lemma near_symm (h : D.near a b) : D.near b a :=
  fun c e => h c e.symm

/-- Number of steps between the integer ranks. -/
def span (a b : R.Index) : ℕ := D.rank a - D.rank b + (D.rank b - D.rank a)

/-- Split the interval at any intermediate leaf until only neighboring
pairs remain. Both subintervals stay in the same descendant block. -/
lemma neighbors (ha : R.Ancestor x (R.base a)) (hb : R.Ancestor x (R.base b)) :
    ReflTransGen (fun i j => D.near i j ∧ R.Ancestor x (R.base i) ∧
      R.Ancestor x (R.base j)) a b := by
  induction hs : D.span a b using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases e : D.near a b
    · exact .single ⟨e, ha, hb⟩
    unfold near at e
    push Not at e
    obtain ⟨k, hk⟩ := e
    have h₁ : D.span a k < n := by
      unfold span at *; omega
    have h₂ : D.span k b < n := by
      unfold span at *; omega
    have h : R.Ancestor x (R.base k) := by
      rcases hk with h | h
      · exact D.block _ _ _ _ ha hb h.1 h.2
      · exact D.block _ _ _ _ hb ha h.1 h.2
    exact (ih _ h₁ ha h rfl).trans (ih _ h₂ h hb rfl)

/-- Restrict prefix switching to consecutive columns, retaining all
paths through a common vertex by the previous lemma. -/
def links : R.Links where
  near := D.near
  symm := D.near_symm
  block _ _ _ := D.neighbors

/-- The full numbered graph includes every possible terminal switch
and every consecutive pair. -/
def link (i j : ℕ) : Prop :=
  ∃ a b, i = D.rank a ∧ j = D.rank b ∧ (D.near a b ∨ b = R.mate a)

lemma switch_link {t : ℝ} (sw : D.links.Switch a b t) : D.link (D.rank a) (D.rank b) := by
  refine ⟨a, b, rfl, rfl, ?_⟩
  exact sw.imp And.left And.left

/-- Prefix links cannot introduce a crossing. The packed-group
argument can therefore use the very same numbered links. -/
theorem noncrossing : Noncrossing D.link := by
  rintro _ _ _ _ ⟨a, b, rfl, rfl, h⟩ ⟨c, d, rfl, rfl, h'⟩ left right outside
  rcases h with ha | rfl
  · exact ha c (.inl ⟨left, right⟩)
  rcases h' with hc | rfl
  · rcases outside with lo | hi
    · exact hc a (.inr ⟨lo, left⟩)
    · exact hc (R.mate a) (.inl ⟨right, hi⟩)
  exact D.tips a c left right outside

variable {Ω : Type*} [MeasurableSpace Ω] [Fintype V]
  (A : Links.Activity D.links Ω) {ω : Ω}

/-- If a chain of active switches exits the interval of a paired
tip, one endpoint of the exiting switch is on a terminal column.
Monotonicity therefore activates the tip itself. -/
theorem tip_of_path (inside : D.rank a < D.rank c ∧ D.rank c < D.rank (R.mate a))
    (outside : D.rank d < D.rank a ∨ D.rank (R.mate a) < D.rank d)
    (path : ReflTransGen (A.link ω) c d) : ω ∈ A.region a (R.top a) := by
  have word : Word (A.link ω) (fun _ => True) c d :=
    ⟨trivial, ReflTransGen.mono (fun _ _ e => ⟨trivial, e, trivial⟩) _ _ path⟩
  obtain ⟨i, j, _, _, ⟨t, sw, h⟩, hi, hj⟩ := word.exit
    (fun k => D.rank a < D.rank k ∧ D.rank k < D.rank (R.mate a)) inside (by omega)
  have tip : D.link (D.rank a) (D.rank (R.mate a)) :=
    ⟨a, _, rfl, rfl, .inr rfl⟩
  have bound := D.noncrossing _ _ _ _ tip (D.switch_link sw) hi.1 hi.2
  have side : j = a ∨ j = R.mate a := by
    have eq : D.rank j = D.rank a ∨ D.rank j = D.rank (R.mate a) := by omega
    exact eq.imp (fun e => D.inj e) (fun e => D.inj e)
  have ht := (D.links.switch_bound (D.links.reverse_switch sw)).2
  have active : ω ∈ A.region j (R.top j) :=
    A.nested j ht ((A.agree sw) ▸ h)
  rcases side with rfl | rfl
  · exact active
  rw [R.top_mate] at active
  rw [A.agree (show D.links.Switch a (R.mate a) (R.top a) from .inr ⟨rfl, rfl⟩)]
  exact active

/-- An inactive paired tip separates the actual refined system, even
if both vertices remain active. -/
theorem separated (μ : MeasureTheory.Measure Ω) {x y : V}
    (inside : D.rank a < D.rank (.inl x) ∧ D.rank (.inl x) < D.rank (R.mate a))
    (outside : D.rank (.inl y) < D.rank a ∨ D.rank (R.mate a) < D.rank (.inl y))
    (off : ω ∉ A.region a (R.top a)) : ¬ (A.system μ true).rel ω x y :=
  fun h => off (D.tip_of_path A inside outside (h.2.2 rfl))

#print axioms near_symm
#print axioms neighbors
#print axioms links
#print axioms switch_link
#print axioms noncrossing
#print axioms tip_of_path
#print axioms separated

end Contour
end GNRS.Column.Root
