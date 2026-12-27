import Proofs.Combinatorics.GNRSVortexPolePaths

/-!
# Retained spokes and the interval budget

In `sub:cut` of `Papers/gnrs-article.tex`, a vertex on the old
perimeter is deleted precisely when its spoke is retained. Each
pole with j retained spokes contributes at most max(1,j) sectors.
These sectors and the one-position intervals at deleted indices
together number at most q + 4(q - 1 + g') for q poles and g'
residual edges. This count concerns the abstract index sets and does
not depend on how they are placed around the new boundary.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.Forest
open SimpleGraph Sum Finset

variable {V P : Type*} [Fintype V] {G F : SimpleGraph V} {Y T : Set V}
  {l : V → V → ℝ} (A : Forest G F Y T l) (π : T → P) (S : Finset Y)

/-- Perimeter indices retained at the tips of the selected spokes. -/
def tips : Finset T := S.image A.endpoint

lemma mem_tips (t : T) : t ∈ A.tips S ↔ (t : V) ∈ A.cut S := by
  rw [tips, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (A.path x).end_mem_support⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, Subtype.ext (A.terminal_on_path x h t.property).symm⟩

lemma tips_count : (A.tips S).card = (A.cut S ∩ T).ncard := by
  have h : A.cut S ∩ T = Subtype.val '' (A.tips S : Set T) := by
    ext v
    constructor
    · rintro ⟨hv, ht⟩
      exact ⟨⟨v, ht⟩, (A.mem_tips S _).mpr hv, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(A.mem_tips S t).mp ht, t.property⟩
  rw [h, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- Sector sizes are counted by assigning each deleted terminal to
its own pole. -/
def spokes (p : P) : Finset T := (A.tips S).filter fun t => π t = p

section
variable [Finite P]

/-- Every retained spoke is actually used by at least one selected
path, and the paths use no other spokes. -/
lemma tip_iff_edge (t : T) :
    t ∈ A.tips S ↔ ∃ x ∈ S,
      s(inl (⟨t, A.inside t.property⟩ : Y), inr (π t)) ∈ ((A.poles π).route (inl x)).edges := by
  let z : Y := ⟨t, A.inside t.property⟩
  rw [A.mem_tips]
  constructor
  · intro h
    have e := (A.spoke_adj π z (π t)).mpr ⟨t.property, rfl⟩
    exact (A.retained_edge π S (u := inl z) h (A.retained_pole S _)).mp e
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, (A.mem_pole_support π x z).mp
      (((A.poles π).route _).fst_mem_support_of_mem_edges he)⟩

end

variable [Fintype P]

lemma sum_spokes : ∑ p : P, (A.spokes π S p).card = (A.tips S).card :=
  (card_eq_sum_card_fiberwise (f := π) (s := A.tips S) (t := univ)
    (fun t _ => mem_univ (π t))).symm

/-- A pole with no selected spoke still contributes a single
sector. This allows the completely uncut case. -/
theorem sector_bound :
    ∑ p : P, max 1 (A.spokes π S p).card ≤ Nat.card P + (A.tips S).card := by
  calc
    _ ≤ ∑ p : P, (1 + (A.spokes π S p).card) := by
      exact sum_le_sum fun _ _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    _ = _ := by rw [sum_add_distrib, A.sum_spokes, Nat.card_eq_fintype_card]; simp

/-- In addition to all nonempty sectors, reserve one singleton
interval for each deleted perimeter vertex. -/
theorem interval_bound (B : SimpleGraph (Y ⊕ P)) (J : Set (Sym2 (Y ⊕ P)))
    (ho : (A.poles π).graph ≤ B) (ht : B.IsTree) :
    let U := A.keep π B J
    (∑ p : P, max 1 (A.spokes π U p).card) + (A.tips U).card ≤
      Nat.card P + 4 * (Nat.card P - 1 + J.ncard) := by
  let U := A.keep π B J
  have h := A.sector_bound π U
  have hc : (A.tips U).card ≤ 2 * (Nat.card P - 1 + J.ncard) := by
    rw [A.tips_count]
    exact A.cut_count π B J ho ht
  dsimp only [U] at h hc ⊢
  omega

#print axioms mem_tips
#print axioms tips_count
#print axioms tip_iff_edge
#print axioms sum_spokes
#print axioms sector_bound
#print axioms interval_bound

end GNRS.Vortex.Forest
