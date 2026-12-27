import Proofs.Combinatorics.GNRSAssemblyCombine
import Proofs.Combinatorics.GNRSAssemblyCoreCompare
import Proofs.Combinatorics.GNRSAssemblyCoreSlots
import Proofs.Combinatorics.GNRSAssemblyList

/-!
# Auxiliary laws for prepared lists of paired slots

For §7 of `Papers/gnrs-article.tex`, realize every prepared list as a
finite measure with the two sweeps of each slot at equal weight. A
compatible averaging update at a station preserves every trace test.
Thus a sequence of such updates at each input gives a global height
law. A reserved pair gives a simultaneous lower bound on all pairs
in the bag. The construction here is deterministic after preparation.
-/

noncomputable section
namespace GNRS.Assembly.Slots
open SimpleGraph Problem Finset Relation
open scoped Classical

variable {V : Type*} [Fintype V] {m n : ℕ} {M : ℝ} {h : V → ℝ}
  {f g : Fin m → V → ℝ} {X : Set V}

/-- A fixed sweep for each scalar with range in the common cutoff.
The fallback only makes the definition total. -/
private def sweep (M : ℝ) (u : V → ℝ) : Law V :=
  if h : ∃ L : Law V, L.Sweep M u then h.choose else Law.blank 0 le_rfl

private lemma valid {u : V → ℝ} (hr : 0 ≤ M) (hu : ∀ x, |u x| ≤ M) :
    (sweep M u).Sweep M u := by
  have ex := Law.exists_sweep u hr (fun x => abs_le.mp (hu x))
  rw [sweep,dite_eq_left ex]
  exact ex.choose_spec

/-- A selected group in one orientation. The output entries have the
same value on the station and sum to the previous group sum there. -/
def Averaged (X : Set V) (U : Finset (Fin m)) (f g : Fin m → V → ℝ) : Prop :=
  (∀ i ∉ U, g i = f i) ∧
  (∀ i ∈ U, ∀ j ∈ U, ∀ x ∈ X, ∀ y ∈ X, f i x < f i y → f j x ≤ f j y) ∧
  ∃ b ∈ U, (∀ i ∈ U, ∀ x ∈ X, g i x = g b x) ∧
    ∀ x ∈ X, ∑ i ∈ U, f i x = U.card * g b x

/-- The updated sweeps have the same summed trace. No condition on
their relative order away from the station is imposed. -/
theorem Averaged.trace {U : Finset (Fin m)} (step : Averaged X U f g) (hM : 0 ≤ M)
    (hf : ∀ i x, |f i x| ≤ M) (hg : ∀ i x, |g i x| ≤ M)
    (H : (V → Bool) → ℝ) (reads : Law.Reads X H) :
    (∑ i, (sweep M (f i)).integral H) = ∑ i, (sweep M (g i)).integral H := by
  obtain ⟨off,ord,b,_,same,mean⟩ := step
  have update : ∑ i ∈ U, (sweep M (f i)).integral H =
      ∑ i ∈ U, (sweep M (g i)).integral H := by
    have base := valid hM (hg b)
    apply (Law.average_trace U f (g b) ord mean (fun i => sweep M (f i)) _
      (fun i _ => valid hM (hf i)) base H reads).trans
    symm
    apply Law.average_trace U g (g b) _ _ (fun i => sweep M (g i)) _
      (fun i _ => valid hM (hg i)) base H reads
    · intro i hi j hj x hx y hy lt
      rw [same j hj x hx,same j hj y hy,← same i hi x hx,← same i hi y hy]
      exact lt.le
    · intro x hx
      rw [sum_congr rfl (fun i hi => same i hi x hx),sum_const,nsmul_eq_mul]
  have outside : ∑ i ∈ univ \ U, (sweep M (f i)).integral H =
      ∑ i ∈ univ \ U, (sweep M (g i)).integral H :=
    sum_congr rfl fun i hi => by rw [off i (mem_sdiff.mp hi).2]
  exact (sum_sdiff (subset_univ U) (f := fun i => (sweep M (f i)).integral H)).symm.trans
    ((congrArg₂ (· + ·) outside update).trans (sum_sdiff (subset_univ U)))

/-- Signed scalar tables, already divided by the list constant. -/
def plus (h : V → ℝ) (f : Fin m → V → ℝ) (i : Fin m) := h + f i
def minus (h : V → ℝ) (f : Fin m → V → ℝ) (i : Fin m) := h - f i

/-- Both orientations must have room in the same cutoff interval. -/
def Room (M : ℝ) (h : V → ℝ) (f : Fin m → V → ℝ) : Prop :=
  (∀ i x, |plus h f i x| ≤ M) ∧ (∀ i x, |minus h f i x| ≤ M)

/-- Changing free slots using the common order in each orientation. -/
def Move (M : ℝ) (h : V → ℝ) (X : Set V) (f g : Fin m → V → ℝ) : Prop :=
  Room M h f ∧ Room M h g ∧ ∃ U, Averaged X U (plus h f) (plus h g) ∧
    Averaged X U (minus h f) (minus h g)

/-- One pair of sweeps per slot, of weight `1/(2m)` each. -/
def law (M : ℝ) (h : V → ℝ) (f : Fin m → V → ℝ) : Law V :=
  (Law.pairSum (fun i => sweep M (plus h f i))
    (fun i => sweep M (minus h f i))).scale (1 / (2 * m)) (by positivity)

omit [Fintype V] in
lemma integral (H : (V → Bool) → ℝ) :
    (law M h f).integral H = 1 / (2 * m) *
      ((∑ i, (sweep M (plus h f i)).integral H) + ∑ i, (sweep M (minus h f i)).integral H) := by
  rw [← sum_add_distrib,← Law.pairSum_integral]
  simp only [law,Law.integral,Law.scale,mul_assoc,mul_sum]
  rfl

theorem agree (hM : 0 ≤ M) (steps : ReflTransGen (Move M h X) f g) :
    (law M h f).AgreeOn (law M h g) X := by
  induction steps with
  | refl => exact Law.AgreeOn.refl _ _
  | tail _ step ih =>
    obtain ⟨hf,hg,U,pos,neg⟩ := step
    apply ih.trans
    intro H reads
    rw [integral,integral,pos.trace hM hf.1 hg.1 H reads,neg.trace hM hf.2 hg.2 H reads]

#print axioms Averaged.trace
#print axioms integral
#print axioms agree

/-- Averaging opposite signs cancels every perturbation exactly. -/
lemma oneMass (hM : 0 ≤ M) (hm : 0 < m) (room : Room M h f) (x : V) :
    (law M h f).oneMass x = M + h x := by
  let H (a : V → Bool) : ℝ := if a x then 1 else 0
  have bit (L : Law V) : L.oneMass x = L.integral H := by
    simp [H,Law.integral,Law.oneMass,mul_ite]
  rw [bit,integral,← sum_add_distrib]
  have cancel (i : Fin m) : (sweep M (plus h f i)).integral H +
      (sweep M (minus h f i)).integral H = 2 * (M + h x) := by
    rw [← bit,← bit,(valid hM (room.1 i)).oneMass,(valid hM (room.2 i)).oneMass]
    simp only [plus,minus,Pi.add_apply,Pi.sub_apply]
    ring
  simp only [cancel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

/-- Contribution of a pair of signed sweeps, before averaging slots. -/
def value (h : V → ℝ) (f : Fin m → V → ℝ) (x y : V) (i : Fin m) : ℝ :=
  max |h x - h y| |f i x - f i y|

lemma cost (hM : 0 ≤ M) (room : Room M h f) (x y : V) :
    (law M h f).cost x y = (∑ i, value h f x y i) / m := by
  have eq (i : Fin m) : (sweep M (plus h f i)).cost x y + (sweep M (minus h f i)).cost x y =
      2 * value h f x y i := by
    rw [(valid hM (room.1 i)).cost,(valid hM (room.2 i)).cost]
    simp only [plus,minus,Pi.add_apply,Pi.sub_apply]
    rw [show h x + f i x - (h y + f i y) = h x - h y + (f i x - f i y) by ring,
      show h x - f i x - (h y - f i y) = h x - h y - (f i x - f i y) by ring]
    have two := (RadialEdge.signed_sweeps (h x - h y) (f i x - f i y) (value h f x y i)
      (le_max_left ..) (le_max_right ..)).1
    unfold value
    linarith only [two]
  rw [law,Law.scale_cost,Law.pairSum,Sampling.cost_mixture]
  simp only [id_eq,Law.plus_cost,one_mul,eq,← mul_sum]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem fits {d : V → V → ℝ} (hM : 0 ≤ M) (hm : 0 < m) (room : Room M h f)
    (hh : ∀ x y, |h x - h y| ≤ d x y)
    (lip : ∀ i x y, |f i x - f i y| ≤ d x y) :
    Fits d h (law M h f) := by
  constructor
  · intro x y
    rw [oneMass hM hm room,oneMass hM hm room,add_sub_add_left_eq_sub]
  · intro x y
    rw [cost hM room]
    apply (div_le_iff₀ (by positivity : 0 < (m : ℝ))).mpr
    have bound : ∀ i ∈ univ, value h f x y i ≤ d x y :=
      fun i _ => max_le (hh x y) (lip i x y)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
      sum_le_sum bound

/-- If two reserved entries differ by twice the normalized noise,
both signs together retain its variation, irrespective of the mean. -/
lemma gain (hM : 0 ≤ M) (room : Room M h f) {i j : Fin m} (ne : i ≠ j)
    (u : V → ℝ) (pair : ∀ x, f i x - f j x = 2 * u x) (x y : V) :
    2 * |u x - u y| / m ≤ (law M h f).cost x y := by
  rw [cost hM room]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have two : 2 * |u x - u y| ≤ value h f x y i + value h f x y j := by
    have identity : 2 * (u x - u y) = (f i x - f i y) - (f j x - f j y) := by
      linarith only [pair x,pair y]
    rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num),← abs_mul,identity]
    exact (abs_sub _ _).trans (add_le_add (le_max_right ..) (le_max_right ..))
  apply two.trans
  rw [← sum_pair ne]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    le_max_of_le_left (abs_nonneg _)

#print axioms oneMass
#print axioms cost
#print axioms fits
#print axioms gain

/-- The auxiliary law on a whole tree, given the lists after the
updates in each bag. `history` tracks the averaging and size bounds
along each path. `compatible` requires that the actual updates between
adjacent lists respect both orders on their adhesion. No gluing,
height or metric estimates are assumed of the output law. -/
theorem auxiliary {G : SimpleGraph V} {l : V → V → ℝ}
    (T : Decomposition G n) (gc : G.Connected) (hl : Lengths G l)
    (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    {a A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hm : 0 < m) (hM : 0 ≤ M)
    (scale : ((m : ℝ) - 1) * a ≤ 1)
    (cutoff : ∀ x, |h x| + ((m : ℝ) - 1) * A ≤ M)
    (F : Fin (n+1) → Fin m → V → ℝ)
    (history : let _ := hl.metric gc
               ∀ b, ReflTransGen (Update a A) 0 (F b))
    (compatible : ∀ b, b ≠ 0 →
      ReflTransGen (Move M h (T.input b)) (F (T.parent b)) (F b)) :
    ∃ L : Law V, Fits (distance G l) h L ∧
      ∀ b, ∀ i j, i ≠ j → ∀ u : V → ℝ, (∀ x, F b i x - F b j x = 2 * u x) →
        ∀ x ∈ T.bag b, ∀ y ∈ T.bag b, 2 * |u x - u y| / m ≤ L.cost x y := by
  let _ := hl.metric gc
  have bounds (b) := list_bound ha hA (history b)
  have room (b) : Room M h (F b) := by
    have size (i x) : |h x| + |F b i x| ≤ M := by
      have e := (bounds b).2.1 i x
      rw [Fintype.card_fin] at e
      exact (add_le_add_right e _).trans (cutoff x)
    exact ⟨fun i x => (abs_add_le _ _).trans (size i x),
      fun i x => (abs_sub _ _).trans (size i x)⟩
  have localLaw (b) : Fits (distance G l) h (law M h (F b)) := by
    apply fits hM hm (room b) hh
    intro i x y
    have e := (bounds b).2.2 i x y
    rw [Fintype.card_fin] at e
    exact e.trans (mul_le_of_le_one_left dist_nonneg scale)
  obtain ⟨L,keep,height,upper⟩ := T.glue_height gc hl (fun b => law M h (F b))
    (fun b hb => (agree hM (compatible b hb)).symm) h
    (fun b x _ y _ => (localLaw b).height x y) (by
      intro x y e
      obtain ⟨b,hx,hy⟩ := T.edge e
      exact ⟨b,hx,hy,((localLaw b).upper x y).trans (hl.dist_le_edge gc e)⟩)
  refine ⟨L,⟨height,upper⟩,?_⟩
  intro b i j ne u pair x hx y hy
  rw [(keep b).cost hx hy]
  exact gain hM (room b) ne u pair x y

#print axioms auxiliary
end GNRS.Assembly.Slots
