import Proofs.Combinatorics.GNRSColumnChartBranch

/-!
# The exact records carried by main and secondary clipping

For each table and each available group, a single decoding function
covers all spatial atoms and the height and ordered alternatives.
It does not depend on the point where the winning comparison was
made. In the ordered case the old height band is retained and the
new list of scale corrections starts empty.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Interpolation Separation Competition

variable {V I W W' : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J K : Set ℝ} {S : Region D J}
  {r κ s : ℝ} {m : ℕ}

namespace MainClip
variable (M : MainClip S r) (closed : IsClosed J) (interval : Set.OrdConnected J)
    (hm : 0 < m) (slots : Slots M.A I W m) (a : Noises I m)
    (low offset : ℝ) (τ : Bool)

/-- The extra ordered address is unused in every main proposal. -/
def record (κ : ℝ) : Branch R → Record D
  | .spatial d => coneRecord M.A closed interval hm (a ∘ slots.cone) κ offset τ
      (-(4*r/10^27)) true d
  | .height => heightRecord D r κ low offset τ (M.s M.c) (r/10^27/m * (a slots.height).val)
  | .ordered => .spatial (Model.start D)

/-- A winning main formula is an allowed chart for every next scale.
The height script and physical displacement are given by the same tag. -/
theorem realized (hk : 0 < κ) (tag : Branch R → W') (x : S.Point) :
    Realized M.A tag (M.record closed interval hm slots a low offset τ κ) κ offset τ false s x
      (M.offer hm (slots.tag tag) κ low a x) := by
  apply Realized.lower
  · refine ⟨_, branches_mem M.A hm (a ∘ slots.cone) x,rfl,?_,?_⟩
    · exact cone_allowed closed interval hm (a ∘ slots.cone) offset τ _ true x _ false
    · exact cone_value closed interval hm (a ∘ slots.cone) offset τ _ true x
  · refine ⟨.height,Set.mem_insert _ _,rfl,Record.height_allowed _ _,?_⟩
    exact height_value offset τ (M.s M.c) hk low _ x

#print axioms record
#print axioms realized
end MainClip

/-- Incorporate the center and the ordered branch's random offset into
the constant part, keeping the full arc for future increments. -/
def orderedRecord (closed : IsClosed K) (interval : Set.OrdConnected K)
    (arc : D.Arc K) (κ offset : ℝ) (τ : Bool) (c : ℝ) : Record D :=
  .spatial ⟨K,closed,interval,.ordered arc (Corrections.empty D),
    physical offset τ κ c,τ⟩

lemma ordered_allowed (closed : IsClosed K) (interval : Set.OrdConnected K)
    (arc : D.Arc K) (offset : ℝ) (τ : Bool) (c : ℝ) (x : S.Point) (inside : x.ht ∈ K) :
    (orderedRecord closed interval arc κ offset τ c).Allowed true s (x.col,x.ht) :=
  ⟨inside,fun _ h => (Finset.notMem_empty _ h).elim,fun _ => rfl⟩

lemma ordered_value (closed : IsClosed K) (interval : Set.OrdConnected K)
    (arc : D.Arc K) (offset : ℝ) (τ : Bool) (c : ℝ) (x : S.Point) :
    (orderedRecord closed interval arc κ offset τ c).value κ (x.col,x.ht) =
      physical offset τ κ (c + arc.field x.col x.ht) := by
  change physical offset τ κ c +
    withSign τ (κ * (arc.field x.col x.ht + (Corrections.empty D).value arc (x.col,x.ht) / 10^22)) = _
  have zero : (Corrections.empty D).value arc (x.col,x.ht) = 0 := by
    simp [Corrections.empty,Corrections.value,Ordered.total]
  rw [zero,zero_div,add_zero]
  cases τ <;> simp [physical,withSign] <;> ring

namespace SecondaryClip
variable (M : SecondaryClip S r) (closed : IsClosed J) (interval : Set.OrdConnected J)
    (oldClosed : IsClosed K) (oldInterval : Set.OrdConnected K)
    (arc : D.Arc K) (hm : 0 < m) (slots : SecondarySlots M.A I W m)
    (a : Noises I m) (low offset : ℝ) (τ : Bool)

/-- The spatial interpolation is negated in the shallow branch.
Only the ordered support is stored on the old band. -/
def record (κ : ℝ) : Branch R → Record D
  | .spatial d => coneRecord M.A closed interval hm (a ∘ slots.cone) κ offset τ
      (M.c + 5*r/10^10) false d
  | .height => heightRecord D r κ low offset τ M.c (r/10^11/m * (a slots.height).val)
  | .ordered => orderedRecord oldClosed oldInterval arc κ offset τ
      (M.c + 5*r/10^10 - 4*M.c + r/10^11/m * (a slots.ordered).val)

/-- All three recorded formulas on a narrow component. The equality
on the support is only needed in the ordinary case. -/
theorem realized (hk : 0 < κ) (tag : Branch R → W') (x : S.Point)
    (support : M.ordinary = true → x.ht ∈ K ∧ arc.field x.col x.ht = 4 * M.L x) :
    Realized M.A tag (M.record closed interval oldClosed oldInterval arc hm slots a low offset τ κ)
      κ offset τ true s x (M.offer hm (slots.tag tag) κ low a x) := by
  have shallow : Realized M.A tag
      (M.record closed interval oldClosed oldInterval arc hm slots a low offset τ κ)
      κ offset τ true s x (signedInput M.A hm slots.cone id (M.c + 5*r/10^10)
        false (slots.tag tag).atomName a x) := by
    refine ⟨_, branches_mem M.A hm (a ∘ slots.cone) x,rfl,?_,?_⟩
    · exact cone_allowed closed interval hm (a ∘ slots.cone) offset τ _ false x _ true
    · exact cone_value closed interval hm (a ∘ slots.cone) offset τ _ false x
  apply Realized.lower
  · refine ⟨.height,Set.mem_insert _ _,rfl,Record.height_allowed _ _,?_⟩
    exact height_value offset τ M.c hk low _ x
  · split
    · apply Realized.lower shallow
      obtain ⟨inside,eq⟩ := support ‹M.ordinary = true›
      refine ⟨.ordered,.inr (Set.mem_insert _ _),rfl,?_,?_⟩
      · exact ordered_allowed oldClosed oldInterval arc offset τ _ x inside
      · rw [record,ordered_value,eq]
        apply congrArg (physical offset τ κ)
        change _ = M.orderedBase x + r/10^11/m * (a slots.ordered).val
        unfold orderedBase
        ring
    · exact shallow

#print axioms record
#print axioms realized
end SecondaryClip
#print axioms ordered_allowed
#print axioms ordered_value
end GNRS.Column.Root.Contour.Region
