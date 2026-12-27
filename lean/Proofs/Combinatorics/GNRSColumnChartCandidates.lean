import Proofs.Combinatorics.GNRSColumnChartCompetition
import Proofs.Combinatorics.GNRSColumnChartRun
import Proofs.Combinatorics.GNRSColumnAtoms

/-!
# Local candidate lists for actual interpolations in a shared table

Embed the interpolation's global keys in the noise table for the step.
The common ancestor supplies one formula and one label rule throughout
the ball, simultaneously for every table. Off the embedded coordinates
the formula is unchanged. Inside them we verify both the individual
perturbation and the later atom estimate for each pair.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open Separation

namespace Competition
variable {I K X W : Type*} {m n N M : ℕ} {q η t : ℝ} {x : X} {S T : Set I}
  {F G : Field I X W m}

/-- A local random input with a deterministic candidate count. -/
def Listed (x : X) (q η t : ℝ) (S : Set I) (F : Field I X W m) (N : ℕ) :=
  ∃ A : ListData x q η t S F, Fintype.card A.J ≤ N

lemma Listed.lower (h : Listed x q η t S F N) (k : Listed x q η t T G M)
    (disj : Disjoint S T) :
    Listed x q η t (S ∪ T) (fun a y => Competition.lower (F a y) (G a y)) (N+M) := by
  obtain ⟨A, ha⟩ := h
  obtain ⟨B, hb⟩ := k
  refine ⟨A.lower B disj, ?_⟩
  change Fintype.card (A.J ⊕ B.J) ≤ _
  rw [Fintype.card_sum]
  exact Nat.add_le_add ha hb

lemma Listed.higher (h : Listed x q η t S F N) (k : Listed x q η t T G M)
    (disj : Disjoint S T) :
    Listed x q η t (S ∪ T) (fun a y => Competition.higher (F a y) (G a y)) (N+M) := by
  obtain ⟨A, ha⟩ := h
  obtain ⟨B, hb⟩ := k
  refine ⟨A.higher B disj, ?_⟩
  change Fintype.card (A.J ⊕ B.J) ≤ _
  rw [Fintype.card_sum]
  exact Nat.add_le_add ha hb

/-- A height shield or ordered support with its own additive offset.
The identifier may include the entire draw but is fixed across points. -/
def shifted (f : X → ℝ) (tag : Noises I m → W) (i : I) (δ : ℝ) : Field I X W m :=
  fun a y => (f y + δ * (a i).val, tag a)

lemma shifted_list (f : X → ℝ) (tag : Noises I m → W) (i : I) {δ : ℝ}
    (slope : ∀ y, |f y - f x| ≤ t) (pos : 0 < δ) (mesh : δ ≤ η) (width : q ≤ δ * m) :
    Listed x q η t {i} (shifted f tag i δ) 1 := by
  have close : Close x t (shifted f tag i δ) := by
    intro a y
    simpa only [shifted, add_sub_add_right_eq_sub] using slope y
  refine ⟨{
    J := Unit
    finite := inferInstance
    val := fun a _ y => f y + δ * (a i).val
    name := fun a _ => tag a
    cover := fun _ _ => ⟨(), rfl⟩
    candidate := fun a _ y => close a y
    variation := close
    own := ?_
    reads := ?_
    distinct := fun j k ne => (ne (Subsingleton.elim j k)).elim
  }, by simp⟩
  · intro _
    refine ⟨i, rfl, δ, pos, mesh, width, fun a b _ => ?_⟩
    dsimp only
    exact le_trans (by linarith only) (le_abs_self _)
  · intro j k hk a b off
    rw [off i (fun h => hk h.symm)]

/-- Varying a slot in an embedded table leaves all its other slots fixed. -/
lemma off_embed (slot : K ↪ I) {i : K} {a b : Noises I m}
    (off : Off (slot i) a b) : Off i (a ∘ slot) (b ∘ slot) :=
  fun j ne => off (slot j) (fun eq => ne (slot.injective eq))

/-- Atoms are compared with a common sign and shift. -/
lemma signed_pair (slot : K ↪ I) {f g : Noises K m → ℝ} {width step : ℝ}
    (pair : Fresh width step (fun a => f a - g a)) (wide : q ≤ width)
    (mesh : step ≤ η) (c : ℝ) (σ : Bool) :
    Fresh q η (fun a : Noises I m =>
      c + withSign σ (f (a ∘ slot)) - (c + withSign σ (g (a ∘ slot)))) := by
  obtain ⟨i, δ, hδ, small, enough, gap⟩ := pair
  refine ⟨slot i, δ, hδ, small.trans mesh, wide.trans enough, fun a b off => ?_⟩
  refine (gap _ _ (off_embed slot off)).trans_eq ?_
  cases σ
  · rw [← abs_neg]
    simp only [withSign, Bool.false_eq_true, ↓reduceIte]
    congr 1
    ring
  · simp [withSign]

open Interpolation

/-- The intercept of an atom is fixed under variation of its own slot. -/
lemma signed_own [PseudoMetricSpace X] {A : Data X} (G : Grid A K m n)
    (slot : K ↪ I) {d : Interpolation.Name} (hd : d.1 ≤ n) (x : X)
    (wide : q ≤ A.q) (mesh : G.step ≤ η) (c : ℝ) (σ : Bool) :
    Own (Set.range slot) q η (fun a : Noises I m =>
      c + withSign σ (atom (G.nodes (a ∘ slot)) d x)) := by
  refine ⟨slot (G.slot d), ⟨_,rfl⟩, G.step, G.pos, mesh, wide.trans G.width.ge, ?_⟩
  intro a b off
  dsimp only
  rw [withSign_sub]
  have eq (v : Noises I m) : atom (G.nodes (v ∘ slot)) d x =
      if d.2.2 = 1 then base (G.nodes (v ∘ slot)) d x - (A.q + G.step * (v (slot (G.slot d))).val)
      else base (G.nodes (v ∘ slot)) d x + (A.q + G.step * (v (slot (G.slot d))).val) := rfl
  rw [eq, eq, G.intercept (e := d) hd (off_embed slot off) le_rfl]
  split
  · exact le_trans (by linarith only) (neg_le_abs _)
  · exact le_trans (by linarith only) (le_abs_self _)

#print axioms Listed.lower
#print axioms Listed.higher
#print axioms shifted_list
#print axioms off_embed
#print axioms signed_pair
#print axioms signed_own
end Competition

namespace Root.Contour.Region
open SimpleGraph Links Interpolation Competition
variable {V I X W : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {A : Data S.Point} {m M : ℕ} {ρ q η t : ℝ}

/-- The signed interpolation from the original shared family of
component formulas, evaluated on arbitrary representatives. -/
def signedInput (A : Data S.Point) (hm : 0 < m) (slot : Key A ↪ I) (view : X → S.Point)
    (c : ℝ) (σ : Bool) (tag : Noises I m → Interpolation.Name × Set R.Index → W) :
    Competition.Field I X W m :=
  fun a y => (c + withSign σ (Q A hm (a ∘ slot) (view y)),
    tag a (label A hm (a ∘ slot) (view y)))

/-- Different inputs may use different band components. Only the paths
from the center to the points being compared must fit in this band. -/
theorem signed_list (thin : Thin A) (hm : 0 < m) (slot : Key A ↪ I) (view : X → S.Point)
    (x : X) (here : S.Here (view x).col) (paths : ∀ y, view y ∈ ball (view x) ρ)
    (hr : 0 ≤ ρ) (small : 500*ρ ≤ A.ζ*A.δ) (budget : 13 ≤ A.ζ*((M : ℝ)-1))
    (wide : q ≤ A.q) (mesh : A.q / m ≤ η) (radius : ρ ≤ t)
    (c : ℝ) (σ : Bool) (tag : Noises I m → Interpolation.Name × Set R.Index → W) :
    Listed x q η t (Set.range slot) (signedInput A hm slot view c σ tag) (6*(M+1)) := by
  obtain ⟨z,hz,all⟩ := common thin here hr small
  obtain ⟨L, size, cover⟩ := list_on_paths thin here hr small budget
  let n := depth A z.col
  let U := grid A hm z.col n (bound A z.col)
  -- All nodes on this chain are determined by their depth. Restrict
  -- the projected list to depths where the shared table is injective.
  let names := (L.image Prod.fst).filter (fun i => i.1 ≤ n)
  have card : Fintype.card ↥names ≤ 6*(M+1) := by
    rw [Fintype.card_coe]
    exact (Finset.card_filter_le ..).trans (Finset.card_image_le.trans size)
  have near (y : X) : dist (view y) (view x) ≤ t := by
    obtain ⟨r, bound, path⟩ := paths y
    exact (path.back.bounds S.B).trans (bound.trans radius)
  have matchValue (a : Noises I m) (y : X) :
      Q A hm (a ∘ slot) (view y) = value (U.nodes (a ∘ slot)) n (view y) :=
    ((all _ (paths y)).2 hm (a ∘ slot)).1
  have listed (a : Noises I m) (y : X) :
      pick (U.nodes (a ∘ slot)) n (view y) ∈ names := by
    refine Finset.mem_filter.mpr ⟨?_, (picked _ _ _).1⟩
    have k := cover _ (paths y) hm (a ∘ slot)
    rw [((all _ (paths y)).2 hm (a ∘ slot)).2] at k
    exact Finset.mem_image.mpr ⟨_,k,rfl⟩
  have used (i : ↥names) : i.1.1 ≤ n := (Finset.mem_filter.mp i.2).2
  refine ⟨{
    J := ↥names
    finite := inferInstance
    val := fun a i y => c + withSign σ (atom (U.nodes (a ∘ slot)) i.1 (view y))
    name := fun a i => tag a (i.1, S.node (threshold A i.1.1) z.col)
    cover := ?_
    candidate := ?_
    variation := ?_
    own := ?_
    reads := ?_
    distinct := ?_
  }, card⟩
  · intro a y
    refine ⟨⟨_, listed a y⟩, ?_⟩
    dsimp only [signedInput]
    rw [matchValue, (picked _ _ _).2.1, ((all _ (paths y)).2 hm (a ∘ slot)).2]
    rfl
  · intro a i y
    rw [withSign_sub]
    exact (atom_short _ _ _ _).trans (near y)
  · intro a y
    dsimp only [signedInput]
    rw [withSign_sub, matchValue, matchValue]
    exact (short _ _ _ _).trans (near y)
  · intro i
    exact signed_own U slot (used i) _ wide mesh c σ
  · intro j i hi a b off
    have eq : a ∘ slot = b ∘ slot :=
      funext fun k => off (slot k) (fun h => hi ⟨k,h⟩)
    rw [eq]
  · intro i j ne
    exact signed_pair slot (U.comparison (used i) (used j)
      (fun h => ne (Subtype.ext h)) (view x)) wide mesh c σ

#print axioms signed_list
end Root.Contour.Region
end GNRS.Column
