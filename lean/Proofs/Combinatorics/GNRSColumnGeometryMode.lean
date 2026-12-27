module

public import Proofs.Combinatorics.GNRSColumnGeometryPrescription
public import Proofs.Combinatorics.GNRSColumnSeparationDecision
public import Proofs.Combinatorics.GNRSColumnSeparationPadded
public import Proofs.Combinatorics.GNRSColumnMode

/-!
# An effective mode of the actual simultaneous stage

Fix the four offsets placing both endpoints in the interior of the
chosen layers and height bands. A missing descent activates a main
cell. With both descents, either a surviving seed is admitted in
one of the two secondary orientations or an ordered increment pays.
All prescriptions apply to the actual kernels of the stage.
-/

@[expose] public section

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Stage
open SimpleGraph Problem Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d : V → V → ℝ} {o : V}
  {R : Root G d o} {D : R.Contour} {F : R.Duo} {r s M : ℝ} {x y : V}
  {n : ℕ} (Z : D.Stage F r s M n) (h j : Noises Bool n)

/-- Every such pair has a successful mode and orientation, and a
bounded prescription of the shared cell coins, independent of all
remaining draws. -/
theorem mode_success (k : (Z.broad h).Levels) (l : (Z.narrow h).Levels)
    (E : D.Eligible F r x y)
    (outer : (Z.broad h).idx ((Z.narrow h).low l) = k.val)
    (sub : (Z.narrow h).band l ⊆ (Z.broad h).band k)
    (hx : (point R x).2 ∈ (Z.narrow h).band l)
    (hy : (point R y).2 ∈ (Z.narrow h).band l)
    (bx : Region.Plateau r (1/10^70) ((Z.broad h).low k) (point R x).2)
    (by' : Region.Plateau r (1/10^70) ((Z.broad h).low k) (point R y).2)
    (nx : Region.Plateau r (1/10^106) ((Z.narrow h).low l) (point R x).2)
    (ny : Region.Plateau r (1/10^106) ((Z.narrow h).low l) (point R y).2)
    (pad : Z.Padded h k x y j) :
    ∃ (m : Fin 4 × Bool) (S : Finset (Set R.Index)) (v : Set R.Index → Bool),
      S.card ≤ 3200000008 ∧ ∀ c, (∀ i ∈ S, c i = v i) →
        (Z.mode h j m c).Every (fun a => D.links.Pays r (1/10^160) F a.P x y) := by
  let P := Z.broad h
  let T := Z.narrow h
  let H := Z.secondaryRun h j false (fun _ => false)
  -- Identify the broad level before comparing the dependent regions.
  obtain ⟨k,hk⟩ := k
  change H.outer l = k at outer
  subst k
  let b : P.Levels := ⟨H.outer l,hk⟩
  let z (a : V) := T.slot l (.inl a)
  have eq (a : V) : H.broad (z a) = P.piece (P.slot b (.inl a)) :=
    (H.broad_slot l sub _).trans (P.piece_slot b _).symm

  have left : (H.broad (z x)).padded ((H.frame (z x) sub).layer (.inl x))
      (r/10^14) (r/10^14/50) (.inl x) := by
    unfold Secondary.layer
    rw [eq x]
    exact pad.fine_x
  have right : (H.broad (z y)).padded ((H.frame (z y) sub).layer (.inl y))
      (r/10^14) (r/10^14/50) (.inl y) := by
    unfold Secondary.layer
    rw [eq y]
    exact pad.fine_y
  have decision := E.decision (H.frame (z x) sub) (H.frame (z y) sub) hx hy
    (H.broad_here l sub _) (H.broad_here l sub _) left right bx by' nx ny
    (H.component (z x) sub) (H.component (z y) sub) (T.here l _) (T.here l _)
  rcases decision with no | no | ⟨w,σ,_,accept⟩ | ⟨w,σ,_,accept⟩ | ⟨σ,gain,_⟩
  · obtain ⟨S,v,size,works⟩ := Z.mainDraw_success h j b E (sub hx) (sub hy)
      pad.main_x bx by' (by rw [← eq x]; exact no)
    exact ⟨(1,false),S,v,size,fun c ok a => (works c ok a).1⟩
  · obtain ⟨S,v,size,works⟩ := Z.mainDraw_success h j b E.reverse (sub hy) (sub hx)
      pad.main_y by' bx (by rw [← eq y]; exact no)
    exact ⟨(1,false),S,v,size,fun c ok a => (works c ok a).2⟩
  · obtain ⟨S,v,size,works⟩ := Z.secondary_success h j σ l sub E w accept hy ny
    exact ⟨(2,σ),S,v,size,fun c ok a => (works c ok a).1⟩
  · obtain ⟨S,v,size,works⟩ := Z.secondary_success h j σ l sub E.reverse w accept hx nx
    exact ⟨(2,σ),S,v,size,fun c ok a => (works c ok a).2⟩
  exact ⟨(3,σ),∅,fun _ => false,by simp,fun _ _ _ => gain⟩

end GNRS.Column.Root.Contour.Stage
