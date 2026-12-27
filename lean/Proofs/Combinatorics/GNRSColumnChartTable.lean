import Proofs.Combinatorics.GNRSColumnChartSecondaryLaw
import Mathlib.Logic.Embedding.Basic

/-!
# A joint finite table for all clipping proposals at one scale

The index type B may include both systems and all processed components.
Only the local key type K b for each proposal is needed. The remaining
two slots are its height and support offsets. An unused support offset
in the main update does not affect any formula. Different proposals are
assigned disjoint blocks before drawing values, with no bound required
on the total number of groups in a processed band.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open Separation Function

namespace Competition
variable {B I : Type*} {K : B → Type*} {m : ℕ}

/-- All interpolation keys and two offsets per proposal. -/
abbrev Blocks (K : B → Type*) := Σ b, K b ⊕ Bool

/-- A block can be embedded in any larger step table. -/
def block (embed : Blocks K ↪ I) (b : B) : K b ⊕ Bool ↪ I :=
  (Embedding.sigmaMk b).trans embed

lemma block_disjoint (embed : Blocks K ↪ I) {b c : B} (ne : b ≠ c) :
    Disjoint (Set.range (block embed b)) (Set.range (block embed c)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,h⟩
  exact ne (congrArg Sigma.fst (embed.injective h.symm))

/-- All table entries may be indexed by a finite ordinal if the
execution requires its random choices to live in universe zero. -/
def enumerate [Fintype B] (K : B → Type*) [∀ b, Fintype (K b)] :
    Blocks K ↪ Fin (Fintype.card (Blocks K)) :=
  (Fintype.equivFin _).toEmbedding

/-- Normalization includes the empty index type. In that case there
is exactly one draw, the empty function. -/
lemma normalized (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) :
    (∑ a : Noises I m, Separation.uniform a) = 1 := by
  have ne : (Fintype.card (Noises I m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Separation.uniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ ne]

#print axioms block_disjoint
#print axioms enumerate
#print axioms normalized
end Competition

namespace Root.Contour.Region
open SimpleGraph Interpolation Competition
variable {V I W B : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {A : Data S.Point} {m : ℕ}

/-- The original interpolation entries and two fresh additive offsets.
Each spatial name records its global node, rather than the column from
which the ball happens to be viewed. -/
def assign (A : Data S.Point) (place : Key A ⊕ Bool ↪ I)
    (spatial : Noises I m → Interpolation.Name × Set R.Index → W)
    (extra : Bool → Noises I m → W) : SecondarySlots A I W m where
  cone := Embedding.inl.trans place
  height := place (.inr false)
  fresh := by
    rintro ⟨i,h⟩
    exact Sum.inl_ne_inr (place.injective h)
  atomName := spatial
  rampName := extra false
  ordered := place (.inr true)
  reserve := by
    rintro (⟨i,h⟩ | h)
    · exact Sum.inl_ne_inr (place.injective h)
    · exact Bool.false_ne_true (Sum.inr.inj (place.injective h)).symm
  orderedName := extra true

lemma assign_used (place : Key A ⊕ Bool ↪ I)
    (spatial : Noises I m → Interpolation.Name × Set R.Index → W)
    (extra : Bool → Noises I m → W) :
    (assign A place spatial extra).used = Set.range place := by
  apply Set.Subset.antisymm
  · rintro _ ((⟨k,rfl⟩ | h) | h)
    · exact ⟨.inl k,rfl⟩
    · exact ⟨.inr false,h.symm⟩
    · exact ⟨.inr true,h.symm⟩
  · rintro _ ⟨k,rfl⟩
    rcases k with k | (_ | _)
    · exact .inl (.inl ⟨k,rfl⟩)
    · exact .inl (.inr rfl)
    · exact .inr rfl

/-- Simultaneous assignment on all groups in the narrow component. -/
def allocate (A : B → Data S.Point) (embed : Blocks (fun b => Key (A b)) ↪ I)
    (spatial : B → Noises I m → Interpolation.Name × Set R.Index → W)
    (extra : B → Bool → Noises I m → W) (b : B) : SecondarySlots (A b) I W m :=
  assign (A b) (Competition.block embed b) (spatial b) (extra b)

/-- This is exactly the independence premise of SecondaryClip.persistence. -/
lemma independent (A : B → Data S.Point) (embed : Blocks (fun b => Key (A b)) ↪ I)
    (spatial : B → Noises I m → Interpolation.Name × Set R.Index → W)
    (extra : B → Bool → Noises I m → W) (b c : B) (ne : b ≠ c) :
    Disjoint (allocate A embed spatial extra b).used (allocate A embed spatial extra c).used := by
  rw [allocate,allocate,assign_used,assign_used]
  exact block_disjoint embed ne

#print axioms assign
#print axioms assign_used
#print axioms allocate
#print axioms independent
end Root.Contour.Region
end GNRS.Column
