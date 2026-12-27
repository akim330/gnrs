import Proofs.Combinatorics.GNRSColumnSeparationMovement
import Proofs.Combinatorics.GNRSColumnChartPersistence
import Proofs.Combinatorics.GNRSColumnTiles
import Proofs.Combinatorics.GNRSColumnJoint

/-!
# The simultaneous main run for one tiling and one cell-coin table

The component-indexed batches use actual finite noise tables. Each
component has a complete independent assignment for its available
kept cells. A vertex uses the same entry in the combined award as in
the local batch, so the activation and suppression tests do not need
to constrain any of the noise coordinates.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Separation Links.Schedule Interpolation Competition

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r M : ℝ} {x y : V}
  {n : ℕ} {j : Fin (n+1)} {c : Set R.Index → Bool}
  {A : D.Valid (1/10^70) r false (F 0)} {T : Tiles D M (r/10^64) n}

/-- Parameters that are fixed before any component tables are drawn. -/
structure MainRun (_A : D.Valid (1/10^70) r false (F 0))
    (_T : Tiles D M (r/10^64) n) (_j : Fin (n+1)) (_c : Set R.Index → Bool) : Prop where
  pos : 0 < r
  hm : 0 < n

namespace MainRun
variable (H : MainRun A T j c)

/-- One finite list of interpolation entries per kept cell, plus two
offsets of which only the first will be read by the main clip. -/
def data (z : T.Site) (b : (T.piece z).Active F r j c) :=
  (b.clip H.pos (T.wide z) (T.size z) A).A

abbrev I (z : T.Site) :=
  Blocks (fun b => Region.Key (H.data z b))

instance finite (z : T.Site) : Fintype (H.I z) := Fintype.ofFinite _

def slots (z : T.Site) (b : (T.piece z).Active F r j c) :
    Region.Slots (H.data z b) (H.I z) Unit n :=
  (Region.allocate (H.data z) (Function.Embedding.refl _)
    (fun _ _ _ => ()) (fun _ _ _ => ()) b).toSlots

def batch (z : T.Site) :
    Region.MainBatch A (T.piece z) ((T.piece z).Active F r j c) (H.I z) n (T.low z.1) :=
  Region.mainBatch A H.pos rfl (T.wide z) (T.size z) j c H.hm (H.slots z)

/-- The local tag of an actual winner includes the cell and the branch. -/
abbrev ι (_H : MainRun A T j c) (z : T.Site) :=
  (T.piece z).Active F r j c × Region.Branch R

def award (z : T.Site) (a : Noises (H.I z) n) : Award D (H.ι z) :=
  (H.batch z).award (by norm_num) a

/-- The component event counts even zero-length changes of column. -/
theorem persistence (z : T.Site) (x : R.Index × ℝ) {t : ℝ}
    (ht : 0 ≤ t) (rad : t ≤ r/10^58) (same : (F 0).common D.links.metric x t)
    (here : (T.piece z).Here x.1)
    (window : ∀ h, |h-x.2| ≤ t → h ∈ T.band z.1) :
    mass Separation.uniform (fun a => ∃ y, D.links.metric x y ≤ t ∧
      (H.award z a).pick x ≠ (H.award z a).pick y) ≤
      ((1 : ℝ) * (6*(Region.generations (1/10^26)+1)+1 : ℕ) + 1)^2 *
        (4*(t/(1/10^70)) + r/n) / (r/10^56) :=
  (H.batch z).persistence (by norm_num) H.pos (by norm_num)
    (by linarith only [T.size z,H.pos]) ht rad same here window

/-- Shorthand for the actual threshold of the combined main update.
This is before a height winner's name is rebased. -/
def signal (draw : ∀ z, Noises (H.I z) n) : R.Index × ℝ → ℝ :=
  (Joint.combined T.loc (fun z => H.award z (draw z))).signal (F 0) (1/10^70)

variable (draw : ∀ z, Noises (H.I z) n) (k : T.Levels)

include H in
lemma location (flat : Region.Plateau r (1/10^70) (T.low k) (point R x).2) :
    T.loc (point R x) = some (T.slot k (.inl x)) := by
  apply T.loc_of_interior _ _ (T.here k (.inl x))
  change (point R x).2 ∈ Set.Ioo (T.low k) (T.low k + r/10^64)
  constructor <;> linarith only [H.pos,flat.1,flat.2]

/-- The global signal changes by at least twice the cutoff when the
active endpoint is padded and does not descend. -/
theorem moved (hx : (point R x).2 ∈ T.band k) (same : D.links.Together F x (5*r))
    (pad : let S := T.piece (T.slot k (.inl x))
           S.padded (Tiling.low (r/1000) j (S.b (.inl x))) (r/1000) (r/1000/50) (.inl x))
    (flat : Region.Plateau r (1/10^70) (T.low k) (point R x).2)
    (no : ¬ Region.Descends r ((oldAt A x).raw ∘ Region.point)
      (vertex (T.piece (T.slot k (.inl x))) x hx))
    (on : c ((T.piece (T.slot k (.inl x))).mainKey r j (.inl x)) = true) :
    2*(1/10^160)*r ≤ |H.signal draw (point R x) - (F 0).field (point R x)| := by
  rw [signal,Joint.signal_at _ (H.location k flat)]
  let z := T.slot k (.inl x)
  exact Region.main_moved A H.pos rfl (T.wide z) (T.size z) j c H.hm (H.slots z)
    (draw z) hx (T.here k (.inl x)) same pad flat no on

/-- Suppression at the other endpoint is valid on its own broad
component, which need not equal the active component. -/
theorem untouched (flat : Region.Plateau r (1/10^70) (T.low k) (point R y).2)
    (off : c ((T.piece (T.slot k (.inl y))).mainKey r j (.inl y)) = false) :
    H.signal draw (point R y) = (F 0).field (point R y) := by
  rw [signal,Joint.signal_at _ (H.location k flat)]
  let z := T.slot k (.inl y)
  exact Region.main_untouched A H.pos rfl (T.wide z) (T.size z) j c H.hm (H.slots z)
    (draw z) off

/-- A main success remains valid for any simultaneous secondary update,
and pays in either order of the original pair. -/
theorem pays (E : D.Eligible F r x y) (hx : (point R x).2 ∈ T.band k)
    (pad : let S := T.piece (T.slot k (.inl x))
           S.padded (Tiling.low (r/1000) j (S.b (.inl x))) (r/1000) (r/1000/50) (.inl x))
    (flat : Region.Plateau r (1/10^70) (T.low k) (point R x).2)
    (other : Region.Plateau r (1/10^70) (T.low k) (point R y).2)
    (no : ¬ Region.Descends r ((oldAt A x).raw ∘ Region.point)
      (vertex (T.piece (T.slot k (.inl x))) x hx))
    (on : c ((T.piece (T.slot k (.inl x))).mainKey r j (.inl x)) = true)
    (off : c ((T.piece (T.slot k (.inl y))).mainKey r j (.inl y)) = false)
    {P : R.Signal} (field : P 0 = H.signal draw) :
    D.links.Pays r (1/10^160) F P x y ∧ D.links.Pays r (1/10^160) F P y x := by
  apply E.moves (s := 0)
  · rw [field]
    exact H.moved draw k hx E.left pad flat no on
  rw [field]
  exact H.untouched draw k other off

#print axioms data
#print axioms finite
#print axioms slots
#print axioms batch
#print axioms award
#print axioms persistence
#print axioms signal
#print axioms location
#print axioms moved
#print axioms untouched
#print axioms pays

end MainRun
end GNRS.Column.Root.Contour
