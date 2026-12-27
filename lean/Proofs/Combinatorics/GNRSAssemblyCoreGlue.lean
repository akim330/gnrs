import Proofs.Combinatorics.GNRSAssemblyTree

/-!
# Conditional gluing of finite oriented cut laws

In §7 of `Papers/gnrs-article.tex`, an adhesion carries an entire distribution
of oriented patterns. We compare these distributions by integrating tests that
only see the adhesion. This includes constant patterns and keeps the original
orientation, both of which matter for the prescribed one-masses.

Conditionally on a common pattern of mass `p`, the two row tables are
independent. Their joint weights are products divided by `p`. When `p = 0`,
all those rows already have weight zero. The marginal identities below work
without a positive total mass or a nonempty interface.
-/

noncomputable section
namespace GNRS.Assembly

open Finset
open scoped Classical

variable {V : Type*}

namespace Law

variable {L M N : Law V} {X Y : Set V}

/-- The integral of a test of oriented bits with respect to the finite law. -/
def integral (L : Law V) (F : (V → Bool) → ℝ) : ℝ := ∑ i, L.w i * F (L.bit i)

/-- A test depends only on `X` if changing bits outside `X` has no effect. -/
def Reads (X : Set V) (F : (V → Bool) → ℝ) : Prop :=
  ∀ a b, Set.EqOn a b X → F a = F b

/-- Equality of the oriented traces on `X`. In particular, each prescribed
pattern on `X` can be tested by its indicator. -/
def AgreeOn (L M : Law V) (X : Set V) : Prop :=
  ∀ F, Reads X F → L.integral F = M.integral F

lemma AgreeOn.refl (L : Law V) (X : Set V) : L.AgreeOn L X := fun _ _ => rfl

lemma AgreeOn.symm (h : L.AgreeOn M X) : M.AgreeOn L X :=
  fun F hf => (h F hf).symm

lemma AgreeOn.trans (h : L.AgreeOn M X) (h' : M.AgreeOn N X) : L.AgreeOn N X :=
  fun F hf => (h F hf).trans (h' F hf)

lemma AgreeOn.mono (h : L.AgreeOn M Y) (sub : X ⊆ Y) : L.AgreeOn M X :=
  fun F hf => h F fun a b hab => hf a b (hab.mono sub)

lemma AgreeOn.mass (h : L.AgreeOn M X) : L.mass = M.mass := by
  simpa [Law.mass, integral] using h (fun _ => 1) (fun _ _ _ => rfl)

lemma AgreeOn.oneMass (h : L.AgreeOn M X) {x : V} (hx : x ∈ X) :
    L.oneMass x = M.oneMass x := by
  simpa [Law.oneMass, integral, mul_ite] using h (fun a => if a x then 1 else 0)
    (fun a b hab => by simp only [hab hx])

lemma AgreeOn.cost (h : L.AgreeOn M X) {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    L.cost x y = M.cost x y := by
  simpa [Law.cost, integral, mul_ite] using h (fun a => if a x = a y then 0 else 1)
    (fun a b hab => by simp only [hab hx, hab hy])

/-- Total mass of rows agreeing on `X` with an arbitrary extension `a`
of the specified pattern. -/
def patternMass (L : Law V) (X : Set V) (a : V → Bool) : ℝ :=
  ∑ i, if Set.EqOn (L.bit i) a X then L.w i else 0

lemma patternMass_congr (L : Law V) {a b : V → Bool} (hab : Set.EqOn a b X) :
    L.patternMass X a = L.patternMass X b := by
  apply sum_congr rfl
  intro i _
  rw [show Set.EqOn (L.bit i) a X ↔ Set.EqOn (L.bit i) b X from
    ⟨fun h => h.trans hab, fun h => h.trans hab.symm⟩]

lemma AgreeOn.patternMass (h : L.AgreeOn M X) (a : V → Bool) :
    L.patternMass X a = M.patternMass X a := by
  let F (b : V → Bool) : ℝ := if Set.EqOn b a X then 1 else 0
  have hf : Reads X F := by
    intro b c hbc
    unfold F
    rw [show Set.EqOn b a X ↔ Set.EqOn c a X from
      ⟨fun p => hbc.symm.trans p, fun p => hbc.trans p⟩]
  simpa [integral, F, mul_ite, Law.patternMass] using h F hf

/-- Any row of positive weight lies over a pattern of positive mass. -/
lemma le_patternMass (L : Law V) (X : Set V) (i : L.Ω) :
    L.w i ≤ L.patternMass X (L.bit i) := by
  let g (j : L.Ω) := if Set.EqOn (L.bit j) (L.bit i) X then L.w j else 0
  have hg (j : L.Ω) (_ : j ∈ univ) : 0 ≤ g j := by
    unfold g
    split
    · exact L.pos _
    · exact le_rfl
  have hii : Set.EqOn (L.bit i) (L.bit i) X := fun _ _ => rfl
  simpa only [g, patternMass, ite_eq_left hii] using single_le_sum hg (mem_univ i)

/-- Put mass only on pairs whose oriented interface bits match exactly. -/
private def coupling (L M : Law V) (X : Set V) (i : L.Ω) (j : M.Ω) : ℝ :=
  if Set.EqOn (M.bit j) (L.bit i) X then
    L.w i * M.w j / L.patternMass X (L.bit i) else 0

private lemma coupling_nonneg (L M : Law V) (X : Set V) (i : L.Ω) (j : M.Ω) :
    0 ≤ L.coupling M X i j := by
  unfold coupling
  split
  · exact div_nonneg (mul_nonneg (L.pos i) (M.pos j)) ((L.pos i).trans (L.le_patternMass X i))
  · exact le_rfl

/-- Recover the left marginal, including rows over null patterns. -/
private lemma coupling_sum (h : L.AgreeOn M X) (i : L.Ω) :
    ∑ j, L.coupling M X i j = L.w i := by
  calc
    _ = L.w i * M.patternMass X (L.bit i) / L.patternMass X (L.bit i) := by
      rw [patternMass, mul_sum, sum_div]
      apply sum_congr rfl
      intro j _
      by_cases e : Set.EqOn (M.bit j) (L.bit i) X <;> simp [coupling, e]
    _ = L.w i := by
      rw [← h.patternMass]
      by_cases e : L.patternMass X (L.bit i) = 0
      · have hw := le_antisymm ((L.le_patternMass X i).trans_eq e) (L.pos i)
        simp [hw]
      · exact mul_div_cancel_right₀ _ e

/-- The same argument in the other direction gives the right marginal. -/
private lemma coupling_symm (h : L.AgreeOn M X) (i : L.Ω) (j : M.Ω) :
    L.coupling M X i j = M.coupling L X j i := by
  unfold coupling
  by_cases e : Set.EqOn (M.bit j) (L.bit i) X
  · rw [ite_eq_left e, ite_eq_left e.symm, h.patternMass, M.patternMass_congr e, mul_comm]
  · rw [ite_eq_right e, ite_eq_right (fun p => e p.symm)]

/-- Glue the actual marginal laws on two sets of vertices. Agreement is
required only on the overlap. No label outside the union is prescribed. -/
theorem AgreeOn.glue (h : L.AgreeOn M (X ∩ Y)) :
    ∃ N : Law V, N.AgreeOn L X ∧ N.AgreeOn M Y := by
  let bit (ij : L.Ω × M.Ω) (x : V) := if x ∈ X then L.bit ij.1 x else M.bit ij.2 x
  let P : Law V :=
    { Ω := L.Ω × M.Ω
      finite := inferInstance
      bit := bit
      w := fun ij => L.coupling M (X ∩ Y) ij.1 ij.2
      pos := fun ij => L.coupling_nonneg M (X ∩ Y) ij.1 ij.2 }
  have expand (F : (V → Bool) → ℝ) : P.integral F =
      ∑ ij : L.Ω × M.Ω, L.coupling M (X ∩ Y) ij.1 ij.2 * F (bit ij) := rfl
  refine ⟨P, ?_, ?_⟩
  · -- On the left, the new bits are literally the original bits.
    intro F hf
    rw [expand, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    have same (j : M.Ω) : F (bit (i,j)) = F (L.bit i) :=
      hf _ _ fun _ hx => ite_eq_left hx
    simp only [same, ← sum_mul, coupling_sum h]
  · -- On the right, these bits agree on all pairs in the support.
    intro F hf
    rw [expand, Fintype.sum_prod_type_right]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ i, M.coupling L (X ∩ Y) j i * F (M.bit j) := by
        apply sum_congr rfl
        intro i _
        rw [← coupling_symm h]
        by_cases e : Set.EqOn (M.bit j) (L.bit i) (X ∩ Y)
        · have same : Set.EqOn (bit (i,j)) (M.bit j) Y := by
            intro x hy
            by_cases hx : x ∈ X
            · exact (ite_eq_left hx).trans (e ⟨hx, hy⟩).symm
            · exact ite_eq_right hx
          rw [hf _ _ same]
        · simp [coupling, e]
      _ = _ := by rw [← sum_mul, coupling_sum h.symm]

#print axioms AgreeOn.refl
#print axioms AgreeOn.symm
#print axioms AgreeOn.trans
#print axioms AgreeOn.mono
#print axioms AgreeOn.mass
#print axioms AgreeOn.oneMass
#print axioms AgreeOn.cost
#print axioms patternMass_congr
#print axioms AgreeOn.patternMass
#print axioms le_patternMass
#print axioms AgreeOn.glue

end Law

namespace Decomposition

variable {G : SimpleGraph V} {n : ℕ} (T : Decomposition G n)

/-- If each new bag agrees exactly with its parent on the adhesion, all
the prescribed bag marginals are realized by one global law. There is no
size restriction on a bag or its intersection with its parent. -/
theorem glue (L : Fin (n+1) → Law V)
    (matchParent : ∀ i, i ≠ 0 → (L i).AgreeOn (L (T.parent i)) (T.input i)) :
    ∃ N : Law V, ∀ i, N.AgreeOn (L i) (T.bag i) := by
  -- In the parent-before-child ordering keep the full trace on every
  -- previous bag. One set of old vertices suffices to sew.
  have stage (m : ℕ) (hm : m ≤ n) :
      ∃ N : Law V, ∀ j : Fin (n+1), j.val ≤ m → N.AgreeOn (L j) (T.bag j) := by
    induction m with
    | zero =>
      refine ⟨L 0, fun j hj => ?_⟩
      have e : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      subst j
      exact Law.AgreeOn.refl _ _
    | succ m ih =>
      obtain ⟨N, keep⟩ := ih (by omega)
      let i : Fin (n+1) := ⟨m+1, by omega⟩
      have hi : i ≠ 0 := by simp [i]
      let old : Set V := {x | ∃ j, j < i ∧ x ∈ T.bag j}
      -- Running intersection forces the whole overlap into the parent.
      have sub : T.bag i ∩ old ⊆ T.input i := by
        rw [input, ite_eq_right hi]
        rintro x ⟨hx, j, hj, hxj⟩
        exact ⟨hx, T.running hj hx hxj⟩
      have par : T.input i ⊆ T.bag (T.parent i) := by
        rw [input, ite_eq_right hi]
        exact Set.inter_subset_right
      have prev := keep (T.parent i) (Nat.le_of_lt_succ (T.earlier i hi))
      have compatible := (matchParent i hi).trans (prev.symm.mono par)
      obtain ⟨P, newBag, oldBags⟩ := (compatible.mono sub).glue
      refine ⟨P, fun j hj => ?_⟩
      rcases lt_or_eq_of_le (show j ≤ i from hj) with hji | rfl
      · have hold : T.bag j ⊆ old := fun _ hx => ⟨j, hji, hx⟩
        exact (oldBags.mono hold).trans (keep j (Nat.le_of_lt_succ hji))
      · exact newBag
  obtain ⟨N, keep⟩ := stage n le_rfl
  exact ⟨N, fun i => keep i (Nat.le_of_lt_succ i.isLt)⟩

/-- Gluing preserves the prescribed height and propagates edge upper
bounds to every pair in the final graph. Lower bounds on any bag can
then be read from the corresponding exact marginal. -/
theorem glue_height [Fintype V] {l : V → V → ℝ}
    (gc : G.Connected) (hl : Problem.Lengths G l)
    (L : Fin (n+1) → Law V)
    (matchParent : ∀ i, i ≠ 0 → (L i).AgreeOn (L (T.parent i)) (T.input i))
    (h : V → ℝ)
    (height : ∀ i, ∀ x ∈ T.bag i, ∀ y ∈ T.bag i,
      (L i).oneMass x - (L i).oneMass y = h x - h y)
    (upper : ∀ x y, G.Adj x y → ∃ i, x ∈ T.bag i ∧ y ∈ T.bag i ∧ (L i).cost x y ≤ l x y) :
    ∃ N : Law V, (∀ i, N.AgreeOn (L i) (T.bag i)) ∧
      (∀ x y, N.oneMass x - N.oneMass y = h x - h y) ∧
      ∀ x y, N.cost x y ≤ Problem.distance G l x y := by
  obtain ⟨N, keep⟩ := T.glue L matchParent
  have step (x y : V) (e : G.Adj x y) :
      N.oneMass x - N.oneMass y = h x - h y ∧ N.cost x y ≤ l x y := by
    obtain ⟨i,hx,hy,hi⟩ := upper x y e
    rw [(keep i).oneMass hx, (keep i).oneMass hy, (keep i).cost hx hy]
    exact ⟨height i x hx y hy, hi⟩
  refine ⟨N, keep, ?_, ?_⟩
  · -- The one-mass offset is constant on edges and hence on each walk.
    intro x y
    obtain ⟨p⟩ := gc x y
    induction p with
    | nil => simp
    | cons e _ ih => linarith only [ih, (step _ _ e).1]
  · intro x y
    obtain ⟨p,hp⟩ := hl.shortest gc x y
    rw [Problem.distance_eq hp]
    exact Problem.along_walk N.cost_self N.triangle (fun x y e => (step x y e).2) p

#print axioms glue
#print axioms glue_height

end Decomposition
end GNRS.Assembly
