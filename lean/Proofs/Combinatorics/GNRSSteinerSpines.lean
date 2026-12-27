import Proofs.Combinatorics.GNRSSteinerFill
import Mathlib.Data.Int.Interval

/-!
# Packing centers chosen on a few geodesics

Choose one center per occupied height interval of each shortest path.
The union of those paths will connect the witnesses to the old groups.
A walk of controlled cost between two centers puts their heights in a
controlled number of intervals, even if it leaves the paths completely.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {S : Set V} {o x y z : V} {d : ℝ}

/-- Every prefix of a shortest walk is shortest within the region. -/
theorem Intrinsic.prefix (D : Intrinsic G l S) {p : G.Walk o x} {q : G.Walk x z}
    (h : Inside S (p.append q)) (e : Signed.cost l (p.append q) = D.d o z) :
    Signed.cost l p = D.d o x := by
  rw [Signed.cost_append] at e
  linarith only [D.minimal _ _ p h.prefix, D.minimal _ _ q h.suffix,
    D.tri h.left h.prefix.right h.right, e]

/-- The distance between points of a common shortest walk equals
the absolute difference of their distances from its start. -/
theorem Intrinsic.on_spine (hl : Lengths G l) (D : Intrinsic G l S)
    {p : G.Walk o z} (h : Inside S p) (e : Signed.cost l p = D.d o z)
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    D.d x y ≤ |D.d o x - D.d o y| := by
  obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp hx
  have hq := D.prefix h e
  rw [Walk.mem_support_append_iff] at hy
  rcases hy with hy | hy
  · obtain ⟨a, b, rfl⟩ := Walk.mem_support_iff_exists_append.mp hy
    have ha := D.prefix h.prefix hq
    have hb := D.minimal _ _ b h.prefix.suffix
    rw [Signed.cost_append] at hq
    rw [D.symm hl h.suffix.left h.prefix.suffix.left]
    exact le_trans (by linarith only [ha, hb, hq]) (le_abs_self _)
  · obtain ⟨a, b, rfl⟩ := Walk.mem_support_iff_exists_append.mp hy
    have h' : Inside S ((q.append a).append b) := (h.prefix.append h.suffix.prefix).append
      h.suffix.suffix
    have eq : Signed.cost l ((q.append a).append b) = D.d o z := by
      simpa only [Signed.cost_append, add_assoc] using e
    have ha := D.prefix h' eq
    rw [Signed.cost_append] at ha
    have hb := D.minimal _ _ a h.suffix.prefix
    exact le_trans (by linarith only [ha, hb, hq]) (neg_le_abs _)

/-- Height interval number for a chosen scale. -/
def slot (d a : ℝ) : ℤ := ⌊a / d⌋

theorem slot_bounds (hd : 0 < d) (a : ℝ) :
    (slot d a : ℝ) * d ≤ a ∧ a < ((slot d a : ℝ) + 1) * d :=
  ⟨(le_div_iff₀ hd).mp (Int.floor_le _), (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)⟩

theorem slot_close (hd : 0 < d) {a b : ℝ} (h : slot d a = slot d b) : |a - b| ≤ d := by
  have ha := slot_bounds hd a
  rw [h] at ha
  obtain ⟨hb, hb'⟩ := slot_bounds hd b
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb, hb']

theorem slot_shift (hd : 0 < d) {a b : ℝ} (k : ℕ) (h : a ≤ b + (k : ℝ) * d) :
    slot d a ≤ slot d b + k := by
  have h' : (slot d a : ℝ) < (slot d b : ℝ) + k + 1 := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [(slot_bounds hd a).1, (slot_bounds hd b).2, h]
  have h'' : slot d a < slot d b + (k : ℤ) + 1 := by exact_mod_cast h'
  omega

/-- The radius bound uses one initial step and at most `h` buffer
steps, each of length `d`. -/
def radius (h : ℕ) (d : ℝ) : ℝ := ((h : ℝ) + 1) * d

/-- Maximum number of relevant lanes times the number of relevant
integer heights for nearby centers. -/
def packing (h : ℕ) : ℕ := (h + 1) * (4 * h + 7)

/-- Local packing measured intrinsically in the region at birth. -/
def Packed (G : SimpleGraph V) (l : V → V → ℝ) (h : ℕ) (d : ℝ)
    (S T : Set V) : Prop :=
  ∀ x ∈ T, ∃ I : Finset V, I.card ≤ packing h ∧
    ∀ y ∈ T, ∀ p : G.Walk x y, Inside S p → Signed.cost l p ≤ 2 * radius h d + d → y ∈ I

/-- The code of a center consists of a lane and an interval number.
The same center may have more than one code, which is harmless. -/
theorem packed_of_codes (hl : Lengths G l) (D : Intrinsic G l S)
    (ho : o ∈ S) (hd : 0 < d) {h : ℕ} {T : Set V}
    {I : Finset V} (hi : I.card ≤ h + 1)
    (rep : I → ℤ → V) (code : ∀ x ∈ T, ∃ i, rep i (slot d (D.d o x)) = x) :
    Packed G l h d S T := by
  intro x _
  let k := 2 * h + 3
  let a := slot d (D.d o x)
  let J := Icc (a - k) (a + k)
  have hj : J.card ≤ 4 * h + 7 := by
    unfold J k
    rw [Int.card_Icc]
    omega
  refine ⟨(univ : Finset I).biUnion (fun i => J.image (rep i)), ?_, ?_⟩
  · apply le_trans (card_biUnion_le_card_mul _ _ (4 * h + 7)
      (fun i _ => card_image_le.trans hj))
    simpa only [card_univ, Fintype.card_coe, packing] using Nat.mul_le_mul_right (4 * h + 7) hi
  intro y hy p hp lp
  have hk : Signed.cost l p ≤ (k : ℝ) * d := by
    unfold k
    push_cast
    unfold radius at lp
    linarith only [lp]
  have f := D.tri ho hp.left hp.right
  have g := D.tri ho hp.right hp.left
  rw [D.symm hl hp.right hp.left] at g
  have near := (D.minimal _ _ p hp).trans hk
  have r := slot_shift hd k (f.trans (add_le_add_right near _))
  have l' := slot_shift hd k (g.trans (add_le_add_right near _))
  obtain ⟨i, e⟩ := code y hy
  refine mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨slot d (D.d o y), ?_, e⟩⟩
  exact mem_Icc.mpr ⟨sub_le_iff_le_add.mpr l', r⟩

#print axioms Intrinsic.prefix
#print axioms Intrinsic.on_spine
#print axioms slot_bounds
#print axioms slot_close
#print axioms slot_shift
#print axioms packed_of_codes

end GNRS.Steiner
