import Proofs.Combinatorics.GNRSColumnInterpolationLaw

/-!
# Removing the auxiliary cap from a band component

Enlarge the cap so it never affects distances in the source component.
A contracted input on that component extends to the other columns by
the constant value at the source. No regularity outside the component
is needed. This permits the use of the shared finite table for inputs
specified by their variation along band paths alone.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Links Interpolation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ}
  (S : Region D I) {i j : R.Index} {s t r : ℝ}

/-- The cap dominates an actual route between any two representatives
of the chosen component. -/
def Wide := ∀ x y : S.Point, S.Here x.col → S.Here y.col →
  ∃ r ≤ S.B, D.links.Travel I x.col x.ht y.col y.ht r

/-- Doubling the cap and adding one band width suffices. -/
theorem wide_exists [Fintype V] (D : R.Contour) {m a : ℝ} (u : R.Index)
    (pos : 0 < a) (mid : m ∈ I) (width : ∀ t ∈ I, |m-t| ≤ a/2) :
    ∃ S : Region D I, S.u = u ∧ S.m = m ∧ S.a = a ∧ S.Wide := by
  obtain ⟨F,hu,hm,ha⟩ := region_exists D u pos mid width
  let B := 2*F.B + F.a
  have route (i) (hi : F.Here i) : ∃ r < F.B, D.links.Travel I F.u F.m i F.m r := by
    obtain ⟨r,p,h⟩ := F.short_path hi
    exact ⟨r,h.trans (F.cap hi),p⟩
  have large (i) (r : ℝ) (p : D.links.Travel I F.u F.m i F.m r) :
      D.radial I F.u F.m F.m B i + F.a < B := by
    obtain ⟨s,hs,q⟩ := route i ⟨r,p⟩
    exact lt_of_le_of_lt (add_le_add_left (q.bounds B) F.a)
      (by unfold B; linarith only [hs,F.room,F.band.pos])
  let T : Region D I := ⟨F.u,F.m,F.a,B,⟨F.band.pos,F.band.source,F.band.mid,F.band.width⟩,
    by unfold B; linarith [F.room,F.band.pos],large⟩
  refine ⟨T,hu,hm,ha,?_⟩
  intro x y hx hy
  obtain ⟨r,hr,p⟩ := route x.col hx
  obtain ⟨s,hs,q⟩ := route y.col hy
  refine ⟨_,?_,(p.vertical x.mem).back.join (q.vertical y.mem)⟩
  change _ ≤ 2*F.B + F.a
  rw [abs_sub_comm x.ht, abs_sub_comm y.ht]
  linarith only [hr,hs,F.band.width x.ht x.mem,F.band.width y.ht y.mem]

variable {S}
lemma Wide.exact_dist (w : S.Wide) (x y : S.Point) (hx : S.Here x.col)
    (hy : S.Here y.col) :
    dist x y = sInf {r | D.links.Travel I x.col x.ht y.col y.ht r} := by
  obtain ⟨r,hr,p⟩ := w x y hx hy
  have bound (s : ℝ) (q : D.links.Travel I x.col x.ht y.col y.ht s) :
      sInf {u | D.links.Travel I x.col x.ht y.col y.ht u} ≤ s :=
    csInf_le ⟨0, fun _ h => (abs_nonneg _).trans (Travel.height h)⟩ q
  exact le_antisymm (le_csInf ⟨r,p⟩ (fun _ q => Travel.bounds q _))
    (le_capped ((bound r p).trans hr) bound)

/-- No path to an outside column, so the cap is the only competitor. -/
lemma outside (x y : S.Point) (hx : S.Here x.col) (hy : ¬ S.Here y.col) :
    S.B ≤ dist x y := by
  exact le_capped le_rfl (fun r p => (hy (reachable (x := x) (y := y)
    hx (ρ := r) ⟨r,le_rfl,p⟩)).elim)

/-- Extend only for evaluating the formula on all representatives.
Inside the chosen component the input is unchanged. -/
theorem Wide.input (w : S.Wide) (p : S.Point → ℝ) {δ ζ : ℝ}
    (pos : 0 < δ) (slack : 0 < ζ) (small : ζ < 1)
    (lip : ∀ x y : S.Point, S.Here x.col → ∀ r, D.links.Travel I x.col x.ht y.col y.ht r →
      |p x - p y| ≤ (1-ζ)*r) :
    ∃ A : Data S.Point, A.δ = δ ∧ A.ζ = ζ ∧ ∀ x : S.Point, S.Here x.col → A.p x = p x := by
  have scale : 0 < 1-ζ := by linarith
  have old (x y : S.Point) (hx : S.Here x.col) (hy : S.Here y.col) :
      |p x - p y| ≤ (1-ζ)*dist x y := by
    obtain ⟨r,hr,q⟩ := w x y hx hy
    rw [mul_comm, ← div_le_iff₀ scale]
    have e (s) (path : D.links.Travel I x.col x.ht y.col y.ht s) :
        |p x - p y| / (1-ζ) ≤ s :=
      (div_le_iff₀ scale).mpr ((lip x y hx s path).trans_eq (mul_comm ..))
    exact le_capped ((e r q).trans hr) e
  let z := S.mid S.u
  have hz : S.Here z.col := ⟨0,.start S.band.mid⟩
  let f := fun x : S.Point => if S.Here x.col then p x else p z
  have mixed (x y : S.Point) (hx : S.Here x.col) (hy : ¬ S.Here y.col) :
      |p x - p z| ≤ (1-ζ)*dist x y :=
    (old x z hx hz).trans (mul_le_mul_of_nonneg_left
      ((D.links.capped_le ..).trans (outside x y hx hy)) scale.le)
  refine ⟨⟨f,δ,ζ,pos,slack,small,?_⟩,rfl,rfl,fun x hx => ite_eq_left hx⟩
  intro x y
  unfold f
  split_ifs with hx hy hy
  · exact old x y hx hy
  · exact mixed x y hx hy
  · rw [abs_sub_comm,dist_comm]
    exact mixed y x hy hx
  · rw [sub_self,abs_zero]
    exact mul_nonneg scale.le dist_nonneg

#print axioms wide_exists
#print axioms Wide.exact_dist
#print axioms outside
#print axioms Wide.input
end GNRS.Column.Root.Contour.Region
