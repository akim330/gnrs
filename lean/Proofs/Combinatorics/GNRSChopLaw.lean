import Proofs.Combinatorics.GNRSChopPieces
import Proofs.Combinatorics.GNRSProbeLaw
import Mathlib.Data.Fintype.Pi

/-!
# Uniform finite padded partitions for graphs with an excluded clique

Use the chopping diameter bound on the graph of short edges. Each point
has a favorable word, giving a uniform lower bound for the probability of
padding its closed ball. The law has the type used in the probe experiment.
-/

noncomputable section
namespace GNRS.Chop
open SimpleGraph ProbeLaw Finset

variable {V : Type*} [MetricSpace V] {G : SimpleGraph V} {n : ℕ}
  {r d t : ℝ} {x y : V}

/-- The given metric is realized by shortest walks in the graph. -/
def Realized (G : SimpleGraph V) : Prop :=
  ∀ x y, Trip G Set.univ x y (dist x y)

lemma trip_of_walk (p : G.Walk x y) :
    Trip G Set.univ x y (Signed.cost (fun a b => dist a b) p) := by
  induction p with
  | nil => exact .stay (Set.mem_univ _)
  | cons e _ ih => exact .step (Set.mem_univ _) e ih

theorem realized_of_distance [Fintype V] (hc : G.Connected)
    (he : Problem.distance G (fun x y => dist x y) = fun x y => dist x y) :
    Realized G := by
  have hl : Problem.Lengths G (fun x y => dist x y) :=
    ⟨fun _ _ e => dist_pos.mpr e.ne, fun _ _ _ => dist_comm _ _⟩
  intro x y
  obtain ⟨p, hp⟩ := hl.shortest hc x y
  have h := Problem.distance_eq hp
  rw [he] at h
  change dist x y = _ at h
  rw [h]
  exact trip_of_walk p

/-- A finite set of diameter and padding certificates. Labels are
representative vertices, sufficient for the later random bits. -/
theorem partition_family [Fintype V] (realized : Realized G)
    (ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin n)) G) (hr : 0 < r) :
    ∃ L : Word n → V → V,
      (∀ c x y, L c x = L c y → dist x y ≤ factor n * r) ∧
      (∀ x, ∃ c, ∀ y, dist x y ≤ r / 8 → L c y = L c x) := by
  classical
  have short : Short (prune G r) r := fun _ _ e => e.2
  obtain ⟨B, hm, hs, _, hd, hp⟩ := short_pieces short hr (prune_excludes r ex)
  let L := fun c x => Classical.choose (show (B c x).Nonempty from ⟨x, hm c x⟩)
  have hl (c x) : L c x ∈ B c x :=
    Classical.choose_spec (show (B c x).Nonempty from ⟨x, hm c x⟩)
  refine ⟨L, ?_, ?_⟩
  · intro c x y e
    have eq := hs c x _ (hl c x)
    rw [e, ← hs c y _ (hl c y)] at eq
    exact hd c x y (eq.symm ▸ hm c y)
  · intro x
    obtain ⟨c, hc⟩ := hp x
    refine ⟨c, ?_⟩
    intro y h
    have eq := hs c x y (hc y _ ((realized x y).prune_short (by linarith only [h, hr])) h)
    have e : (⟨B c y, y, hm c y⟩ : {S : Set V // S.Nonempty}) =
        ⟨B c x, x, hm c x⟩ := Subtype.ext eq.symm
    have eq' := congrArg (fun S : {S : Set V // S.Nonempty} => Classical.choose S.property) e
    exact eq'

/-- Fraction of the target diameter which is padded. -/
def alpha (n : ℕ) : ℝ := (factor n)⁻¹ / 8

/-- Lower probability, depending only on the excluded clique. -/
def prob (n : ℕ) : ℝ := (Fintype.card (Word n) : ℝ)⁻¹

theorem alpha_pos (n : ℕ) : 0 < alpha n := by
  have hp : 0 < factor n := by linarith only [factor_ge n]
  unfold alpha
  positivity

theorem alpha_le (n : ℕ) : alpha n ≤ 1 / 8 :=
  div_le_div_of_nonneg_right
    (inv_le_one_of_one_le₀ (by linarith only [factor_ge n] : 1 ≤ factor n)) (by norm_num)

theorem prob_pos (n : ℕ) : 0 < prob n := by
  unfold prob
  positivity

lemma prob_total (n : ℕ) : ∑ _c : Word n, prob n = 1 := by
  have h := Fintype.card_pos (α := Word n)
  rw [sum_const, card_univ, nsmul_eq_mul, prob, mul_inv_cancel₀]
  exact_mod_cast h.ne'

/-- Padded partitions on exactly the given mesh. The labels on points
outside the mesh are arbitrary. One word works simultaneously for
every neighbor in the prescribed closed ball of the center. -/
theorem mesh_law {S : Finset V} {F : SimpleGraph S}
    (hc : F.Connected) (realized : Realized F)
    (ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin n)) F)
    (hd : 0 < d) (ht : t ≤ alpha n * d) :
    Nonempty (PartitionLaw V S (Word n) S d t (prob n)) := by
  classical
  have hf : 0 < factor n := by linarith only [factor_ge n]
  let r := d / factor n
  have hr : 0 < r := div_pos hd hf
  have he : factor n * r = d := mul_div_cancel₀ d hf.ne'
  have ht' : t ≤ r / 8 := ht.trans_eq (by unfold alpha r; rw [div_eq_mul_inv d]; ring)
  obtain ⟨L, upper, pad⟩ := partition_family realized ex hr
  let o := Classical.choice hc.nonempty
  let tag := fun c v => if h : v ∈ S then L c ⟨v,h⟩ else o
  have eq (c) (v) (h : v ∈ S) : tag c v = L c ⟨v,h⟩ := dite_eq_left h
  refine ⟨⟨univ, fun _ => prob n, tag, fun _ _ => (prob_pos n).le, prob_total n, ?_, ?_⟩⟩
  · intro c _ v hv w hw h
    rw [eq c v hv, eq c w hw] at h
    exact (upper _ _ _ h).trans_eq he
  · intro v hv
    obtain ⟨c, hn⟩ := pad ⟨v,hv⟩
    refine ⟨{c}, subset_univ _, by rw [sum_singleton], ?_⟩
    intro i hi w hw h
    obtain rfl := mem_singleton.mp hi
    rw [eq _ w hw, eq _ v hv]
    exact hn ⟨w,hw⟩ (h.trans ht')

#print axioms trip_of_walk
#print axioms realized_of_distance
#print axioms partition_family
#print axioms alpha_pos
#print axioms alpha_le
#print axioms prob_pos
#print axioms prob_total
#print axioms mesh_law

end GNRS.Chop
