import Proofs.Combinatorics.GNRSWidthCondition

/-!
# Carrying estimates through an upward transition

Every later operation preserves total column masses conditionally
on its input. Jensen therefore preserves both the one-column and
two-column estimates. The stronger centering identity must be
carried only while the particular slot is frozen.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {i j : I} {s : Finset I} {X Y : Set V}
  {P : Trial (I → Law V)} {A B C : I → Law V} {m g : ℝ} {x y : V}

variable {Q : (I → Law V) → Trial (I → Law V)}

/-- A fresh operation which leaves an individual slot conditionally
centered, and whose other outputs do not use that slot. -/
structure PreservesSlot (Q : (I → Law V) → Trial (I → Law V)) (i : I) : Prop where
  ignore : ∀ F : (I → Law V) → ℝ, Ignores i F → Ignores i (fun B => (Q B).E F)
  factor : ∀ F : (I → Law V) → ℝ, Ignores i F → ∀ B x m,
    (Q B).E (fun C => F C * ((C i).oneMass x - m)) =
      (Q B).E F * ((B i).oneMass x - m)

theorem Centered.bind (h : Centered P i x m) (pres : PreservesSlot Q i) :
    Centered (P.bind Q) i x m := by
  intro F free
  rw [Trial.bind_E]
  apply Eq.trans _ (h _ (pres.ignore F free))
  apply Trial.congr
  intro j
  exact pres.factor _ free _ _ _

/-- In particular the deterministic lift respects all unselected
slots. This includes noninterference for every *other* slot. -/
theorem Centered.replace [Fintype V] (h : Centered P i x m) (hi : i ∉ s)
    (A : I → Law V) (X : Set V) : Centered (P.map (Width.replace X s A)) i x m := by
  intro F free
  have ignore : Ignores i (fun B => F (Width.replace X s A B)) :=
    fun _ _ same => free _ _ (replace_frozen hi same)
  rw [Trial.map_E]
  apply Eq.trans _ (h _ ignore)
  apply Trial.congr
  intro j
  rw [untouched hi]

variable [Fintype I]

/-- Conditional conservation of the unnormalized total at every column. -/
def Conserves (P : Trial (I → Law V)) (Q : (I → Law V) → Trial (I → Law V)) : Prop :=
  P.All fun B => ∀ x, (Q B).E (fun C => total C x) = total B x

theorem Conserves.mean (h : Conserves P Q) (x : V) :
    (P.bind Q).E (fun B => total B x) = P.E (fun B => total B x) := by
  rw [Trial.bind_E]
  exact P.congr (fun i => h i x)

theorem Spread.bind (lower : Spread P x g) (h : Conserves P Q) :
    Spread (P.bind Q) x g := by
  intro t
  apply (lower t).trans
  apply P.bind_abs (g := fun B => t + total B x)
  intro i
  rw [Trial.plus, Trial.const, h i x]

theorem Separate.bind (lower : Separate P x y g) (h : Conserves P Q) :
    Separate (P.bind Q) x y g := by
  intro t
  apply (lower t).trans
  apply P.bind_abs (g := fun B => t + (total B x - total B y))
  intro i
  rw [Trial.plus, Trial.const, Trial.minus, h i x, h i y]

variable [Fintype V]

theorem replace_conserves (compare : P.All fun B => (pool s A).Below (pool s B) X) :
    ∀ j x, total (Width.replace X s A (P.val j)) x = total (P.val j) x :=
  fun j x => replace_total (compare j) x

theorem replace_mean (compare : P.All fun B => (pool s A).Below (pool s B) X) (x : V) :
    (P.map (Width.replace X s A)).E (fun B => total B x) = P.E (fun B => total B x) := by
  rw [Trial.map_E]
  exact P.congr (fun j => replace_conserves compare j x)

theorem Spread.replace (lower : Spread P x g)
    (compare : P.All fun B => (pool s A).Below (pool s B) X) :
    Spread (P.map (Width.replace X s A)) x g := by
  intro t
  rw [Trial.map_E]
  apply (lower t).trans_eq
  apply Trial.congr
  intro j
  rw [replace_conserves compare j x]

theorem Separate.replace (lower : Separate P x y g)
    (compare : P.All fun B => (pool s A).Below (pool s B) X) :
    Separate (P.map (Width.replace X s A)) x y g := by
  intro t
  rw [Trial.map_E]
  apply (lower t).trans_eq
  apply Trial.congr
  intro j
  rw [replace_conserves compare j x, replace_conserves compare j y]

#print axioms PreservesSlot
#print axioms Centered.bind
#print axioms Centered.replace
#print axioms Conserves
#print axioms Conserves.mean
#print axioms Spread.bind
#print axioms Separate.bind
#print axioms replace_conserves
#print axioms replace_mean
#print axioms Spread.replace
#print axioms Separate.replace

end GNRS.Width
