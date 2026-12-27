import Proofs.Combinatorics.GNRSColumnGeometrySurviving
import Proofs.Combinatorics.GNRSColumnChartPersistence

/-!
# Actual kept batches for the secondary update

One common coin per broad g-cell thins the active groups across
all narrow components. For a fixed component, allocate a fresh block
of interpolation variables and both additive offsets to every kept
clip. The packing proof before thinning supplies persistence of the
resulting winner law.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Secondary
open SimpleGraph Problem Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r u v : ℝ} {x y : V}
  {I J : Set ℝ} {S : D.Region J} {T : D.Region I} {n : ℕ} {j : Fin (n+1)}
  {A : D.Valid (1/10^70) r false (F 0)} {B : D.Valid (1/10^106) r true (F 1)}
  {H : Secondary A B T J u v j} {σ : Bool}
  {N : Type*} {m : ℕ}
open Interpolation Separation Competition

/-- Keep each active group precisely when its shared cell coin is on. -/
abbrev Kept (H : Secondary A B T J u v j) (S : D.Region J)
    (σ : Bool) (coins : Set R.Index → Bool) :=
  {b : H.Active S σ // coins b.1.1 = true}

namespace Component
variable (c : H.Component S) (σ : Bool) (coins : Set R.Index → Bool) (hm : 0 < m)
  (draw : ∀ b : H.Kept S σ coins, Region.SecondarySlots (b.1.clip c).A N Unit m)
  (indep : ∀ b d, b ≠ d → Disjoint (draw b).used (draw d).used)

/-- This is the canonical realization of the clip hypotheses, for
any assignment of disjoint draw coordinates. -/
def batch : Region.SecondaryBatch B S (H.Kept S σ coins) N m v where
  band := by rw [H.narrow]; congr 2; ring
  hm := hm
  σ := σ
  clip b := b.1.clip c
  slots := draw
  key b := b.1.1.name
  target b := b.1.1.target
  independent := indep
  boundary b := b.1.boundary c
  eligible b := b.1.eligible c

/-- Thinning preserves the pre-step packing witnesses. -/
theorem batch_surviving {z : S.Point} (here : S.Here z.col) :
    ∃ P : T.Old, Nonempty (Region.SecondaryClip.Surviving P H.sub
      (c.batch σ coins hm draw indep).clip z) :=
  c.surviving (fun b : H.Kept S σ coins => b.val) Subtype.val_injective here


/-- A distinct block for every kept group on this component. -/
abbrev Inputs := Blocks (fun b : H.Kept S σ coins => Region.Key (b.1.clip c).A)

def slots (m : ℕ) (b : H.Kept S σ coins) :
    Region.SecondarySlots (b.1.clip c).A (c.Inputs σ coins) Unit m :=
  Region.allocate (fun d : H.Kept S σ coins => (d.1.clip c).A) (Function.Embedding.refl _)
    (fun _ _ _ => ()) (fun _ _ _ => ()) b

lemma independent (m : ℕ) (b d : H.Kept S σ coins) (ne : b ≠ d) :
    Disjoint (c.slots σ coins m b).used (c.slots σ coins m d).used :=
  Region.independent (m := m) (fun e : H.Kept S σ coins => (e.1.clip c).A)
    (Function.Embedding.refl _) (fun _ _ _ => ()) (fun _ _ _ => ()) b d ne

def assigned : Region.SecondaryBatch B S (H.Kept S σ coins) (c.Inputs σ coins) m v :=
  c.batch σ coins hm (c.slots σ coins m) (c.independent σ coins m)


#print axioms batch
#print axioms batch_surviving
#print axioms slots
#print axioms independent
#print axioms assigned

end Component
end GNRS.Column.Root.Contour.Secondary
