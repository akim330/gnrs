import Proofs.Combinatorics.GNRSColumnJoint
import Proofs.Combinatorics.GNRSColumnTiles

/-!
# Transferring the active component's marginal to a whole plane

At a fixed height shift, sample a different table for every component
of every processed band. On a ball avoiding height boundaries a single
marginal controls all changes of identifier. In particular there is
no union bound over the number of columns, components or bands.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Tiles
open SimpleGraph Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {w M t r κ L : ℝ} {n : ℕ}
  {F : Plane (R.Index × ℝ)} {can : Bool}
  (T : Tiles D M w n) (A : Valid D κ r can F)
  {I ι : T.Site → Type*}

/-- Component laws on the full finite index set for this tiling. -/
def tables (I : T.Site → Type*) [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)] :
    Draw (∀ z, Noises (I z) n) :=
  Draw.product (fun z => Draw.noise (I z) n)

variable (B : ∀ z, Noises (I z) n → Award D (ι z))

/-- Joint award read from a sampled tuple of local tables. -/
def collect (a : ∀ z, Noises (I z) n) : Award D (Σ z, ι z) :=
  Joint.combined T.loc fun z => B z (a z)

/-- The name observed on any representative inside the ball is
dictated by a single sampled coordinate and the old name. -/
lemma stable {x : V}
    (avoid : ¬ Boundary (Tiling.step w n) (point R x).2 t T.shift)
    (same : F.common D.links.metric (point R x) t)
    (a : ∀ z, Noises (I z) n)
    (good : let z := T.slot (T.level x) (.inl x)
      ∀ y, D.links.metric (point R x) y ≤ t →
        (B z (a z)).pick (point R x) = (B z (a z)).pick y) :
    ((T.collect B a).new A).common D.links.metric (point R x) t := by
  let z := T.slot (T.level x) (.inl x)
  have center : T.loc (point R x) = some z := T.loc_vertex (k := T.level x) rfl
  apply Joint.common_at A (fun i => B i (a i)) same center (T.loc_ball avoid)
  intro y hy
  exact (B z (a z)).name_eq A (same y hy) (good y hy).symm

variable [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)]

/-- An event involving all the tables is bounded by the marginal
failure event at the center. -/
theorem persistence {x : V}
    (avoid : ¬ Boundary (Tiling.step w n) (point R x).2 t T.shift)
    (same : F.common D.links.metric (point R x) t)
    (bound : ∀ z : T.Site, (T.piece z).Here (.inl x) →
      (∀ h, |h - (point R x).2| ≤ t → h ∈ T.band z.1) →
      mass Separation.uniform (fun a => ∃ y, D.links.metric (point R x) y ≤ t ∧
        (B z a).pick (point R x) ≠ (B z a).pick y) ≤ L) :
    (T.tables I).prob (fun a =>
      ¬ ((T.collect B a).new A).common D.links.metric (point R x) t) ≤ L := by
  let z := T.slot (T.level x) (.inl x)
  let bad (a : Noises (I z) n) := ∃ y, D.links.metric (point R x) y ≤ t ∧
    (B z a).pick (point R x) ≠ (B z a).pick y
  have window : ∀ h, |h - (point R x).2| ≤ t → h ∈ T.band z.1 :=
    Tiling.covers T.width avoid
  refine le_trans ((T.tables I).prob_mono (F := fun a => bad (a z)) ?_) ?_
  · intro a fail
    by_contra h
    exact fail (T.stable A B avoid same a fun y hy =>
      by_contra fun ne => h ⟨y,hy,ne⟩)
  · rw [tables,Draw.marginal,Draw.noise_prob]
    exact bound z (T.here _ _) window

#print axioms tables
#print axioms collect
#print axioms stable
#print axioms persistence

end GNRS.Column.Root.Contour.Tiles
