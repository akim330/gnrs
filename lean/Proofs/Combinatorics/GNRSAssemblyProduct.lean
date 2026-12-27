import Proofs.Combinatorics.GNRSAssemblyCube
import Proofs.Combinatorics.GNRSAssemblyThresholds
import Proofs.Combinatorics.GNRSAssemblyModel
import Proofs.Combinatorics.GNRSMinorSize
import Proofs.Combinatorics.GNRSMinorComponent

/-!
# A fixed prescribed-height factor excludes a complete minor

Use a product of a Hamming cube with a vertical interval. For the
vertical height all positive rows are increasing along every vertical
line and across the upward diagonals of each square. In the central
levels, antipodes must get a large disagreement at every level,
whereas scalar concentration bounds the sum over those levels.
This is a finite obstruction for the all-reweightings input of assembly.
-/

noncomputable section
namespace GNRS.Assembly.Cube
open Finset SimpleGraph Problem

variable {n m : ℕ} {β : ℝ}

/-- Leave a margin of at least the cube diameter at either end.
The extra levels allow us to bound the mass of every relevant row. -/
abbrev Tower (n : ℕ) := Point n × Fin (3*n+1)

/-- The scalar to be prescribed is the level number. -/
def level (a : Tower n) : ℝ := a.2.val

/-- The maximum product metric. Moving up one level can change any
one horizontal coordinate without increasing the price. -/
def price (a b : Tower n) : ℝ := max (hammingDist a.1 b.1 : ℝ) |level a - level b|

lemma price_self (a : Tower n) : price a a = 0 := by simp [price]

lemma price_symm (a b : Tower n) : price a b = price b a := by
  rw [price,price,hammingDist_comm,abs_sub_comm]

lemma price_triangle (a b c : Tower n) : price a c ≤ price a b + price b c := by
  apply max_le
  · have tri : (hammingDist a.1 c.1 : ℝ) ≤ hammingDist a.1 b.1 + (hammingDist b.1 c.1 : ℝ) :=
      by exact_mod_cast hammingDist_triangle a.1 b.1 c.1
    exact tri.trans (add_le_add (le_max_left ..) (le_max_left ..))
  · exact (abs_sub_le (level a) (level b) (level c)).trans
      (add_le_add (le_max_right ..) (le_max_right ..))

/-- The lower end of the reference column. -/
def base (n : ℕ) : Tower n := (fun _ => false,0)

/-- Its upper end. These two points control all rows used for the
central levels. -/
def peak (n : ℕ) : Tower n := (fun _ => false,Fin.last _)

/-- Column of central levels above one cube vertex. -/
def window (x : Point n) (t : Fin n) : Tower n := (x,⟨n + t.val, by omega⟩)

lemma price_ends (n : ℕ) : price (base n) (peak n) = 3 * (n : ℝ) := by
  simp [price,level,base,peak]

lemma price_opp (x : Point n) (t : Fin n) :
    price (window x t) (window (antipode x) t) = n := by
  simp [price,window,level,opposite]

/-- A row on a tight pair is increasing. -/
lemma rises {L : Law (Tower n)}
    (height : ∀ x y, L.oneMass x - L.oneMass y = level x - level y)
    (upper : ∀ x y, L.cost x y ≤ price x y)
    {i : L.Ω} (hi : 0 < L.w i) {a b : Tower n}
    (room : (hammingDist a.1 b.1 : ℝ) ≤ level b - level a) :
    L.bit i a ≤ L.bit i b := by
  have nonneg := (Nat.cast_nonneg (hammingDist a.1 b.1) (α := ℝ)).trans room
  apply Bool.le_iff_imp.mpr
  apply L.saturated _ i hi
  rw [height]
  apply (upper a b).trans
  rw [price,abs_sub_comm,abs_of_nonneg nonneg,max_eq_right room]

/-- One step upward suffices both within a column and to a neighboring
column. The relation is used for every pair of levels in order. -/
lemma room_next {x y : Point n} (near : hammingDist x y ≤ 1) {s t : Fin n} (st : s < t) :
    (hammingDist (window x s).1 (window y t).1 : ℝ) ≤
      level (window y t) - level (window x s) := by
  have h : hammingDist x y + (n + s.val) ≤ n + t.val := by omega
  rw [le_sub_iff_add_le]
  unfold level
  exact_mod_cast h

lemma room_base (x : Point n) (t : Fin n) :
    (hammingDist (base n).1 (window x t).1 : ℝ) ≤ level (window x t) - level (base n) := by
  have h : hammingDist (base n).1 x ≤ n := by simpa using
    (hammingDist_le_card_fintype (x := (base n).1) (y := x))
  rw [show level (base n) = 0 by simp [level,base],sub_zero]
  unfold level
  exact_mod_cast h.trans (Nat.le_add_right n t.val)

lemma room_peak (x : Point n) (t : Fin n) :
    (hammingDist (window x t).1 (peak n).1 : ℝ) ≤ level (peak n) - level (window x t) := by
  have h : hammingDist x (peak n).1 ≤ n := by simpa using
    (hammingDist_le_card_fintype (x := x) (y := (peak n).1))
  rw [le_sub_iff_add_le]
  have h' : hammingDist x (peak n).1 + (n + t.val) ≤ 3*n := by omega
  unfold level
  exact_mod_cast h'

variable {L : Law (Tower n)}

/-- Charge all horizontal antipodal disagreements of one row to
its contribution at the outside pair. The arbitrary total mass of
constant rows would give no useful bound. -/
lemma row_bound (hm : 0 < m) (hn : n = m*m)
    (height : ∀ x y, L.oneMass x - L.oneMass y = level x - level y)
    (upper : ∀ x y, L.cost x y ≤ price x y) (i : L.Ω) :
    (∑ x : Point n, ∑ t : Fin n,
        if L.bit i (window x t) = L.bit i (window (antipode x) t) then 0 else L.w i) ≤
      (if L.bit i (base n) = L.bit i (peak n) then 0 else L.w i) *
        ((Fintype.card (Point n) : ℝ) * m) := by
  rcases (L.pos i).eq_or_lt with zero | hi
  · simp [← zero]
  by_cases eq : L.bit i (base n) = L.bit i (peak n)
  · -- Every central point lies between the same two outer bits.
    have same (x : Point n) (t : Fin n) : L.bit i (window x t) = L.bit i (base n) :=
      le_antisymm ((rises height upper hi (room_peak x t)).trans_eq eq.symm)
        (rises height upper hi (room_base x t))
    simp [same,eq]
  let p (x : Point n) (t : Fin n) := L.bit i (window x t)
  have up {x y : Point n} (near : hammingDist x y ≤ 1) :
      ∀ s t, s < t → p x s ≤ p y t :=
    fun _ _ st => rises height upper hi (room_next near st)
  have mono (x) : Monotone (p x) :=
    monotone_iff_forall_lt.mpr fun _ _ h => up (by simp) _ _ h
  let f (x) := Columns.count (p x)
  have edge (x y) (near : hammingDist x y ≤ 1) : |f x - f y| ≤ 1 := by
    have xy : f x ≤ f y + 1 := Columns.shift (up near)
    have yx : f y ≤ f x + 1 := Columns.shift (up (by rwa [hammingDist_comm]))
    rw [abs_le]
    constructor <;> linarith only [xy,yx]
  rw [ite_eq_right eq]
  calc
    _ = L.w i * ∑ x, |f x - f (antipode x)| := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => Columns.charge _ (mono x) (mono (antipode x))
    _ ≤ _ := mul_le_mul_of_nonneg_left (mean hm hn f edge) hi.le

/-- Sum the bound over the original finite row space. All horizontal
costs are measured by one law, so the outside cost is paid once. -/
theorem sum_bound (hm : 0 < m) (hn : n = m*m)
    (height : ∀ x y, L.oneMass x - L.oneMass y = level x - level y)
    (upper : ∀ x y, L.cost x y ≤ price x y) :
    ∑ x : Point n, ∑ t : Fin n, L.cost (window x t) (window (antipode x) t) ≤
      (3 * n : ℝ) * ((Fintype.card (Point n) : ℝ) * m) := by
  have ends := upper (base n) (peak n)
  rw [price_ends] at ends
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ends (by positivity))
  unfold Law.cost
  rw [sum_mul]
  have total := sum_le_sum (s := univ) fun i _ => row_bound hm hn height upper i
  rw [sum_comm] at total
  conv_lhs => enter [2, x]; rw [sum_comm]
  exact total

/-- Quantitative obstruction. The lower bound applies once per level,
while the mean upper bound is paid only on the outside pair. -/
theorem obstruction (hm : 0 < m) (hn : n = m*m) (law : HeightLaw (@price n) level β) :
    β * m ≤ 3 := by
  obtain ⟨M, height, bounds⟩ := law
  let N : ℝ := Fintype.card (Point n)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : (n : ℝ) = (m : ℝ) * m := by exact_mod_cast hn
  have pos : 0 < (n : ℝ) := hn'.symm ▸ mul_pos hm' hm'
  apply le_of_mul_le_mul_right _ (show 0 < N * n * m by positivity)
  calc
    _ = N * (n * (β * (n : ℝ))) := by rw [hn']; ring
    _ = ∑ _x : Point n, ∑ _t : Fin n, β * (n : ℝ) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, N]
    _ ≤ ∑ x : Point n, ∑ t : Fin n, M.cost (window x t) (window (antipode x) t) := by
      refine sum_le_sum fun x _ => sum_le_sum fun t _ => ?_
      simpa only [price_opp] using (bounds (window x t) (window (antipode x) t)).1
    _ ≤ 3 * (n : ℝ) * (N * m) := sum_bound hm hn height (fun x y => (bounds x y).2)
    _ = _ := by ring

/-- One explicit excluded clique order for a given square root of the
test dimension. It is always positive, including at dimension zero. -/
def order (m : ℕ) := Fintype.card (Tower (m*m))

lemma order_pos (m : ℕ) : 0 < order m := Fintype.card_pos

/-- A graph supporting the same factor for every reweighting cannot
model the clique on the tower when the test dimension is large enough. -/
theorem excludes {V : Type*} [Fintype V] {G : SimpleGraph V}
    (core : Prescribed G β) (hb : 0 < β) (large : 3 < β * m) :
    ¬ Minor (⊤ : SimpleGraph (Fin (order m))) G := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro eq; norm_num [eq] at large)
  intro model
  let e := Fintype.equivFin (Tower (m*m))
  have law := on_clique_model core hb (model.restrict e e.injective)
    price level price_self price_symm price_triangle (fun _ _ => le_max_right ..)
  exact large.not_ge (obstruction hm rfl law)

/-- The same exclusion holds after taking a disjoint union of any
finite number of qualifying components, including the empty union. -/
theorem excludes_components {V : Type*} [Fintype V] {G : SimpleGraph V}
    (core : Componentwise G β) (hb : 0 < β) (large : 3 < β * m) :
    ¬ Minor (⊤ : SimpleGraph (Fin (order m))) G := by
  classical
  exact Minor.exclude_components (order_pos m) fun C => excludes (core C) hb large

#print axioms price_self
#print axioms price_symm
#print axioms price_triangle
#print axioms price_ends
#print axioms price_opp
#print axioms rises
#print axioms room_next
#print axioms room_base
#print axioms room_peak
#print axioms row_bound
#print axioms sum_bound
#print axioms obstruction
#print axioms order_pos
#print axioms excludes
#print axioms excludes_components

end GNRS.Assembly.Cube
