import Proofs.Combinatorics.GNRSColumnIntrinsic

/-!
# Deterministic lists and stability on intrinsic closed balls

A path of length at most twice the radius suffices for each point.
Thus equality at the radius causes no problem even if shortest
paths were not yet available. The same local list applies for all
noises, independently of the table mesh.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Links Interpolation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ}
  {S : Region D I} {i j : R.Index} {s t r : ℝ}

variable (A : Data S.Point) {n m : ℕ}

open Separation
variable {A} {x y : S.Point} {ρ : ℝ} {M : ℕ}

/-- Labels include the component as well as the slot. For a local list
all component sets are read off a single chain of ancestors. -/
theorem list_on_paths (thin : Thin A) (here : S.Here x.col)
    (hr : 0 ≤ ρ) (small : 500*ρ ≤ A.ζ*A.δ) (budget : 13 ≤ A.ζ*((M : ℝ)-1)) :
    ∃ L : Finset (Interpolation.Name × Set R.Index), L.card ≤ 6*(M+1) ∧
      ∀ y ∈ ball x ρ, ∀ {m : ℕ} (hm : 0 < m) (a : Table A m), label A hm a y ∈ L := by
  obtain ⟨z,hz,all⟩ := common thin here hr small
  let n := depth A z.col
  let f := fun d : Interpolation.Name => (d,S.node (threshold A d.1) z.col)
  refine ⟨(Grid.candidates n M).image f, Finset.card_image_le.trans ?_, ?_⟩
  · rw [← Fintype.card_coe]
    exact Grid.size
  intro y hy m hm a
  obtain ⟨lev,use⟩ := all y hy
  obtain ⟨value_eq,name_eq⟩ := use hm a
  refine Finset.mem_image.mpr ⟨pick (chain A hm a z.col) n y,Grid.mem_iff.mpr
    ⟨?_,(picked _ _ _).1⟩,name_eq.symm⟩
  have hz' := reachable here hz
  apply (spaced hm a thin hz' (below A z.col)).recent
  · rw [← value_eq]
    exact accurate hm a thin y (reachable here hy)
  intro lt k
  have level := S.level hz' ((increasing A (Nat.sub_le n M)).trans (below A z.col))
    (thin.dichotomy _) k
  refine far_of_radial (o := S.mid S.u) (a := S.a) (by linarith [thin.width,S.band.pos])
    budget lt ?_ ?_
  · change threshold A (depth A z.col) - S.a ≤ _
    linarith only [lev, S.radial_lower y, S.band.pos]
  · change S.b (S.port (threshold A (n-M)) z.col k) ≤ threshold A (n-M) + 2*S.a
    linarith only [level.2,S.band.pos]

lemma Wide.path (w : S.Wide) (hx : S.Here x.col) (hy : S.Here y.col)
    (hr : 0 < ρ) (hd : dist x y ≤ ρ) : y ∈ ball x (2*ρ) := by
  rw [w.exact_dist x y hx hy] at hd
  obtain ⟨r,_,p⟩ := w x y hx hy
  obtain ⟨s, q, hs⟩ := exists_lt_of_csInf_lt
    (show {t | D.links.Travel I x.col x.ht y.col y.ht t}.Nonempty from ⟨r,p⟩)
    (hd.trans_lt (show ρ < 2*ρ by linarith))
  exact ⟨s,hs.le,q⟩

/-- Deterministic candidate list for the intrinsic closed ball. -/
theorem Wide.list (w : S.Wide) (thin : Thin A) (here : S.Here x.col)
    (hr : 0 < ρ) (small : 1000*ρ ≤ A.ζ*A.δ) (budget : 13 ≤ A.ζ*((M : ℝ)-1)) :
    ∃ L : Finset (Interpolation.Name × Set R.Index), L.card ≤ 6*(M+1) ∧
      ∀ y : S.Point, S.Here y.col → dist x y ≤ ρ →
      ∀ {m : ℕ} (hm : 0 < m) (a : Table A m), label A hm a y ∈ L := by
  obtain ⟨L,size,cover⟩ := list_on_paths thin here (ρ := 2*ρ) (by positivity)
    (by linarith only [small]) budget
  exact ⟨L,size,fun y hy hd => cover y (w.path here hy hr hd)⟩

/-- The exact finite-grid bound for a closed ball of positive radius. -/
theorem Wide.stability [Fintype V] (w : S.Wide) (thin : Thin A) (hm : 0 < m)
    (here : S.Here x.col) (hr : 0 < ρ) (small : 1000*ρ ≤ A.ζ*A.δ)
    (budget : 13 ≤ A.ζ*((M : ℝ)-1)) :
    mass uniform (fun a : Table A m => ∃ y : S.Point, S.Here y.col ∧ dist x y ≤ ρ ∧
      label A hm a x ≠ label A hm a y) ≤
      (6*((M : ℝ)+1))^2 * (8*ρ + A.q / m) / A.q := by
  have h := Region.stability thin hm here (ρ := 2*ρ) (by positivity)
    (by linarith only [small]) budget
  rw [show 4*(2*ρ) = 8*ρ by ring] at h
  refine (mass_mono (fun a => by unfold uniform; positivity) ?_).trans h
  rintro a ⟨y,hy,hd,ne⟩
  exact ⟨y,w.path here hy hr hd,ne⟩

#print axioms list_on_paths
#print axioms Wide.path
#print axioms Wide.list
#print axioms Wide.stability
end GNRS.Column.Root.Contour.Region
