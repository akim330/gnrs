module

public import Proofs.Combinatorics.GNRSAssemblyPadded
public import Proofs.Combinatorics.GNRSAssemblyTests

/-!
# Replacing a launch block by a fresh uniform draw

For §8 of `Papers/gnrs-article.tex` the launch to test depends on the
ordered pair. A single averaged law must serve every pair. Swap the
tested block with an extra uniform block before summing. This leaves
the distribution of all blocks unchanged and exposes exactly the
independent grid required by `Samples`. No division by a conditioning
event is involved, even for rows with zero preparation weight.
-/

@[expose] public section

noncomputable section
namespace GNRS.Assembly.Schedule
open Finset Function

variable {J I Ω : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [Fintype Ω] {V : Type*} [PseudoMetricSpace V] {h : V → ℝ} {k : ℕ}

section
variable {B : Type} [Fintype B] [Nonempty B]

/-- The auxiliary sample keeps the old coordinate so the operation
is an involution on the finite product space. -/
private lemma exchange (j : J) (g : (J → B) → ℝ) :
    (∑ t : J → B, (∑ u : B, g (update t j u)) / (Fintype.card B : ℝ)) = ∑ t, g t := by
  let swap (p : (J → B) × B) := (update p.1 j p.2,p.1 j)
  have twice : Involutive swap := by
    rintro ⟨t,u⟩
    simp [swap,update_idem]
  have perm := Equiv.sum_comp twice.toPerm (fun p => g p.1)
  change (∑ p : (J → B) × B, g (update p.1 j p.2)) = ∑ p : (J → B) × B, g p.1 at perm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at perm
  rw [← sum_div,perm]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  exact mul_div_cancel_left₀ _ (by positivity)

omit [Fintype Ω] in
/-- Projecting a product with a uniform finite space preserves the
mass of every collection of preparations. -/
private lemma marginal (w : Ω → ℝ) (S : Finset Ω) :
    (∑ p ∈ S ×ˢ (univ : Finset B), w p.1 / (Fintype.card B : ℝ)) = ∑ i ∈ S, w i := by
  rw [sum_product]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
end

/-- Average once over all preparations and grid vectors. For any
chosen block the same law admits the exact per-test disintegration,
including the padding event, cutoff margins and frozen-index bound. -/
theorem disintegrate (hk : 0 < k) (w : Ω → ℝ) (pos : ∀ i, 0 ≤ w i)
    (one : ∑ i, w i = 1) (L : Ω → (J → I → Fin (8*k)) → Law V)
    (fits : ∀ i t, Fits dist h (L i t)) :
    ∃ E : Law V, Fits dist h E ∧
      ∀ (N : ℕ) (j : J) (P : Finset V) (y x z : V) (r π M : ℝ) (padded : Finset Ω)
        (F : Ω → (J → I → Fin (8*k)) → V → ℝ),
        π ≤ ∑ i ∈ padded, w i →
        (∀ i ∈ padded, ∀ t, ∀ v ∈ P, Steep k r
          (fun u => F i (update t j u) x - F i (update t j u) v)) →
        (∀ i t, r ≤ |F i t x - (-M)| ∧ r ≤ |F i t x - M|) →
        (∀ i t, |F i t x - F i t z| ≤ 2 * dist x z) →
        (∀ i t, ∃ b ∈ insert (-M) (insert M (P.image (F i t))),
          |F i t z - b| ≤ 2 * N * (L i t).cost y z) →
        Samples E k N P y x z r π := by
  let : NeZero (8*k) := ⟨by omega⟩
  let A := I → Fin (8*k)
  let B := J → A
  let p (a : Ω × B) := w a.1 / (Fintype.card B : ℝ)
  have nn (a) : 0 ≤ p a := div_nonneg (pos _) (Nat.cast_nonneg _)
  have total : ∑ a, p a = 1 := by
    simpa only [univ_product_univ] using (marginal (B := B) w univ).trans one
  let rows (a : Ω × B) := L a.1 a.2
  refine ⟨_,Fits.average p nn total rows (fun a => fits _ _),?_⟩
  intro N j P y x z r π M padded F mass steep ends move keep
  refine ⟨Ω × B,I,inferInstance,inferInstance,inferInstance,p,padded ×ˢ univ,M,
    fun a u => F a.1 (update a.2 j u),fun a u => (L a.1 (update a.2 j u)).cost y z,
    nn,total,mass.trans_eq (marginal w padded).symm,fun _ _ => Law.nonneg ..,?_,
    fun a ha v hv => steep _ (mem_product.mp ha).1 a.2 v hv,
    fun _ _ => ends _ _,fun _ _ => move _ _,fun _ _ => keep _ _⟩
  rw [Sampling.cost_mixture,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [p,rows,id_eq,← mul_sum]
  rw [exchange j (fun t => (L i t).cost y z)]
end GNRS.Assembly.Schedule
