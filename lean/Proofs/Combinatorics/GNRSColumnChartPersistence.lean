import Proofs.Combinatorics.GNRSColumnChartMainBatch
import Proofs.Combinatorics.GNRSColumnChartSecondaryBatch

/-!
# Persistence of the actual winners on a closed disk

The center paths in an old chart give the oscillation of its comparison
field. The same argument applies to the ordered support in a secondary
proposal. On a full height window the preparation of radial cells,
groups, signs and coins is now fixed. Only the finite interpolation
table is random. The event below quantifies over *every* representative
in the ball, including zero-distance representatives at switches.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph Interpolation Separation Competition

variable {V I B : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J K : Set ℝ} {S : Region D J} {T : Region D K}
  {r κ ρ low : ℝ} {m : ℕ} {F : Plane (R.Index × ℝ)}
  {x y : R.Index × ℝ} {can : Bool}

namespace Valid

/-- Old comparison in a common ball. The constant drops to one in A. -/
lemma old_variation (A : Valid D κ r can F) (σ : Bool)
    (same : F.common D.links.metric x ρ) (near : D.links.metric x y ≤ ρ) :
    |A.old σ y - A.old σ x| ≤ 5*ρ := by
  rw [old,old,same y near]
  exact ((A.model (F.name x)).comparison_slope σ (A.path same near)).trans
    (by linarith only [near])

lemma main_variation (A : Valid D κ r false F)
    (same : F.common D.links.metric x ρ) (near : D.links.metric x y ≤ ρ) :
    |A.old true y - A.old true x| ≤ ρ := by
  rw [old,old,same y near,Model.comparison_diff]
  exact ((A.model (F.name x)).base.ordinary (A.plain x) (A.path same near)).trans near

end Valid

namespace Region
variable [Fintype B] [Fintype I] [DecidableEq I]

namespace MainBatch
variable {A : Valid D κ r false F} (M : MainBatch A S B I m low)

/-- No radial boundary needs to be removed, even for a kept cell that
contains only a single representative of the disk. -/
theorem persistence (hk : 0 < κ) (hr : 0 < r) (tiny : κ ≤ 1/10^6)
    (width : 10^6*S.a ≤ 1/10^26*(r/10^27/8)) (hρ : 0 ≤ ρ) (rad : ρ ≤ r/10^58)
    (same : F.common D.links.metric x ρ) (here : S.Here x.1)
    (window : ∀ t, |t-x.2| ≤ ρ → t ∈ J) :
    mass Separation.uniform (fun a => ∃ y, D.links.metric x y ≤ ρ ∧
      (M.award hk a).pick x ≠ (M.award hk a).pick y) ≤
      ((1 : ℝ) * (6*(generations (1/10^26)+1)+1 : ℕ) + 1)^2 *
        (4*(ρ/κ) + r/m) / (r/10^56) := by
  let vis := S.disk_views window here hρ
  let out := fun a (u : D.links.Disk x ρ) => (M.round hk a).result u.1
  let old := fun u : D.links.Disk x ρ => A.old true u.1
  have top (a : Noises I m) (u : D.links.Disk x ρ) :
      Maximum (old u,none) (fun b => (S.view window u).col ∈ (M.clip b).C)
        (fun b => (M.clip b).offer M.hm (M.draw b) κ low a (S.view window u)) (out a u) :=
    (M.round hk a).maximum (S.view window u) (vis.reaches u)
  have lip (b : B) (u : D.links.Disk x ρ) (hu : (S.view window u).col ∈ (M.clip b).C)
      (w : S.Point) (hw : w ∈ ball (S.view window (D.links.origin x hρ)) ρ)
      (inCell : w.col ∈ (M.clip b).C) :
      (M.clip b).s w - (M.clip b).s (S.view window u) ≤ 2*ρ := by
    rw [M.agrees b w inCell, M.agrees b _ hu]
    have hw' : D.links.metric x (w.col,w.ht) ≤ ρ := S.disk_of_ball hw
    change A.old true (w.col,w.ht) - A.old true u.1 ≤ _
    linarith only [(abs_le.mp (A.main_variation same hw')).2,
      (abs_le.mp (A.main_variation same u.2)).1]
  have prob := MainClip.persistence M.hm vis hr width hk tiny rad low M.clip M.draw
    M.disjoint old none (fun u => A.main_variation same u.2)
    (fun b u h => M.agrees b _ h) lip out top
  refine (mass_mono (fun a => by unfold Separation.uniform; positivity) ?_).trans prob
  rintro a ⟨y,near,ne⟩
  exact ⟨⟨y,near⟩,ne⟩

#print axioms persistence
end MainBatch

namespace SecondaryBatch
variable {A : Valid D κ r true F} (M : SecondaryBatch A S B I m low)

/-- The conditional law on a narrow component, with one pre-step
packing witness at the center. Groups not meeting the center need
not be assigned a common old identifier with the center. -/
theorem persistence (hk : 0 < κ) (hr : 0 < r) (tiny : κ ≤ 1/10^6)
    (wide : S.Wide) (width : 10^6*S.a ≤ 1/10*(r/10^11/8)) (hρ : 0 ≤ ρ) (rad : ρ ≤ r/10^58)
    (same : F.common D.links.metric x ρ) (here : S.Here x.1)
    (window : ∀ t, |t-x.2| ≤ ρ → t ∈ J)
    {P : T.Old} {sub : J ⊆ K}
    (survive : SecondaryClip.Surviving P sub M.clip (S.view window (D.links.origin x hρ)))
    (thin : T.a ≤ r/10^20) (room : r < T.B) :
    mass Separation.uniform (fun a => ∃ y, D.links.metric x y ≤ ρ ∧
      (M.award hk a).pick x ≠ (M.award hk a).pick y) ≤
      ((1600000002 : ℝ) * (6*(generations (1/10)+1)+2 : ℕ) + 1)^2 *
        (4*(ρ/κ) + r/m) / (r/10^56) := by
  let vis := S.disk_views window here hρ
  let out := fun a (u : D.links.Disk x ρ) => (M.round hk a).result u.1
  let old := fun u : D.links.Disk x ρ => A.old M.σ u.1
  have top (a : Noises I m) (u : D.links.Disk x ρ) :
      Maximum (old u,none) (fun b => (M.clip b).domain (S.view window u))
        (fun b => (M.clip b).offer M.hm (M.draw b) κ low a (S.view window u)) (out a u) :=
    (M.round hk a).maximum (S.view window u) (vis.reaches u)
  have lip (b : B) (u : D.links.Disk x ρ) (hu : (M.clip b).domain (S.view window u))
      (w : S.Point) (hw : w ∈ ball (S.view window (D.links.origin x hρ)) ρ)
      (inside : (M.clip b).domain w) :
      (M.clip b).old w - (M.clip b).old (S.view window u) ≤ 10*ρ := by
    rw [M.agrees b w (reachable vis.here hw) inside, M.agrees b _ (vis.reaches u) hu]
    have hw' : D.links.metric x (w.col,w.ht) ≤ ρ := S.disk_of_ball hw
    change A.old M.σ (w.col,w.ht) - A.old M.σ u.1 ≤ _
    linarith only [(abs_le.mp (A.old_variation M.σ same hw')).2,
      (abs_le.mp (A.old_variation M.σ same u.2)).1]
  have slope (b : B) (ordinary : (M.clip b).ordinary = true)
      (hx : (M.clip b).domain (S.view window (D.links.origin x hρ)))
      (u : D.links.Disk x ρ) (hu : (M.clip b).domain (S.view window u)) :
      |(M.clip b).L (S.view window u) - (M.clip b).L (S.view window (D.links.origin x hρ))| ≤ ρ := by
    obtain ⟨e,_,_,_,left⟩ := M.eligible b _ vis.here hx
    have right := (M.eligible b _ (vis.reaches u) hu).2.2.2.2
    rw [left ordinary,right ordinary,← e]
    exact ((A.model (F.name x)).support_slope (M.target b) (A.path same u.2)).trans u.2
  have indep : ∀ b c, b ≠ c → Disjoint (M.draw b).used (M.draw c).used :=
    fun b c ne => M.independent b c ne
  have prob := SecondaryClip.persistence vis wide M.interval M.closed hr width hk tiny rad low
    M.clip M.hm M.draw indep survive thin room M.boundary old none
    (fun u => A.old_variation M.σ same u.2) (fun b u h => M.agrees b _ (vis.reaches u) h)
    lip slope out top
  refine (mass_mono (fun a => by unfold Separation.uniform; positivity) ?_).trans prob
  rintro a ⟨y,near,ne⟩
  exact ⟨⟨y,near⟩,ne⟩

#print axioms persistence
end SecondaryBatch
end Region
#print axioms Valid.old_variation
#print axioms Valid.main_variation
end GNRS.Column.Root.Contour
