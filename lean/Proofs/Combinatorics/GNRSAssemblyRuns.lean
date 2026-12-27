import Proofs.Combinatorics.GNRSAssemblyTemporary

/-!
# Retaining pairs of slots along active runs

For §7 of `Papers/gnrs-article.tex`, work first with deterministic
contractive scalars at launches. Retain one pair witnessing each
continuing scale, then install new scalars only in free slots. The
scalar in a witness is a function on the entire host, so it gives a
bound in every subsequent bag on every branch of the run.
-/

noncomputable section
namespace GNRS.Assembly.Slots
open SimpleGraph Problem Runs Relation Finset

variable {V : Type*} [Fintype V] {k m n q : ℕ} {X : Set V} {h : V → ℝ}
  {f : Fin m → V → ℝ} {a A M : ℝ}

/-- The noise for a scale is still recoverable from its reserved pair.
The mean in those two slots need not be known. -/
def Records (f : Fin m → V → ℝ) (u : V → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ ∀ x, f i x - f j x = 2 * u x

section
variable [PseudoMetricSpace V]

/-- At most two indices per retained scale are unavailable. Even if
two scales have the same witnesses, the union bound still works. -/
lemma install (small : X.ncard ≤ k) (many : 2*q + (Nat.factorial k)^2 < m)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (cutoff : ∀ x, |h x| + ((m : ℝ) - 1) * A ≤ M)
    (hist : ReflTransGen (Update a A) 0 f)
    (R : Finset ℤ) (budget : R.card ≤ q) (u : ℤ → V → ℝ)
    (old : ∀ z ∈ R, Records f (u z))
    (v : V → ℝ) (zero : ∀ x ∈ X, v x = 0) (size : ∀ x, |v x| ≤ A)
    (lip : ∀ x y, |v x - v y| ≤ a * dist x y) :
    ∃ g, Update a A f g ∧ Move M h X f g ∧ Records g v ∧ ∀ z ∈ R, Records g (u z) := by
  let : NeZero m := ⟨by omega⟩
  unfold Records at old
  choose! i j spec using old
  let U := R.biUnion fun z => {i z,j z}
  have bound : U.card ≤ R.card * 2 := by
    apply card_biUnion_le_card_mul
    intro z hz
    rw [card_pair (spec z hz).1]
  have free : (Nat.factorial k)^2 < (univ \ U).card := by
    have e := card_sdiff_add_card_eq_card (subset_univ U)
    rw [card_univ,Fintype.card_fin] at e
    omega
  obtain ⟨s,hs,t,ht,ne,put⟩ := reserve small _ free ha hA cutoff hist
  obtain ⟨g,step,move,off,pair⟩ := put v zero size lip
  have same (p) (hp : p ∈ U) : g p = f p := by
    apply off
    simp only [mem_insert,mem_singleton]
    exact not_or.mpr ⟨fun eq => (mem_sdiff.mp hs).2 (eq ▸ hp),
      fun eq => (mem_sdiff.mp ht).2 (eq ▸ hp)⟩
  refine ⟨g,step,move,⟨s,t,ne,pair⟩,fun z hz => ⟨i z,j z,(spec z hz).1,?_⟩⟩
  rw [same (i z) (mem_biUnion.mpr ⟨z,hz,mem_insert_self ..⟩),
    same (j z) (mem_biUnion.mpr ⟨z,hz,by simp⟩)]
  exact (spec z hz).2

/-- Release all but the continuing set `R`. During the induction only
the continuing and already launched scales consume space. -/
theorem prepare (small : X.ncard ≤ k) (many : 2*q + (Nat.factorial k)^2 < m)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (cutoff : ∀ x, |h x| + ((m : ℝ) - 1) * A ≤ M)
    (hist : ReflTransGen (Update a A) 0 f)
    (R S : Finset ℤ) (budget : (R ∪ S).card ≤ q) (u : ℤ → V → ℝ)
    (old : ∀ z ∈ R, Records f (u z)) (zero : ∀ z ∈ S, ∀ x ∈ X, u z x = 0)
    (size : ∀ z ∈ S, ∀ x, |u z x| ≤ A)
    (lip : ∀ z ∈ S, ∀ x y, |u z x - u z y| ≤ a * dist x y) :
    ∃ g, ReflTransGen (Update a A) 0 g ∧ ReflTransGen (Move M h X) f g ∧
      ∀ z ∈ R ∪ S, Records g (u z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f,hist,.refl,by simpa using old⟩
  | @insert z S _ ih =>
    have sub : S ⊆ insert z S := subset_insert ..
    have smaller := (card_le_card (union_subset_union (Subset.refl R) sub)).trans budget
    obtain ⟨g,past,moves,keep⟩ := ih smaller (fun b hb => zero b (sub hb))
      (fun b hb => size b (sub hb)) (fun b hb => lip b (sub hb))
    obtain ⟨g',step,move,pair,rest⟩ := install small many ha hA cutoff past _ smaller u keep
      (u z) (zero z (mem_insert_self ..)) (size z (mem_insert_self ..))
      (lip z (mem_insert_self ..))
    refine ⟨g',past.tail step,moves.tail move,?_⟩
    intro b hb
    rcases mem_union.mp hb with h | h
    · exact rest b (mem_union_left _ h)
    rcases mem_insert.mp h with rfl | h
    · exact pair
    · exact rest b (mem_union_right _ h)
end

#print axioms install
#print axioms prepare

/-- The same slot count works at all vertices of all trees with the
given adhesion bound. This is the article's $N_q$ for active runs. -/
def runCount (k : ℕ) := 2 * (4 * k.choose 2) + (Nat.factorial k)^2 + 2

lemma runCount_gt (k : ℕ) : 1 < runCount k := by unfold runCount; omega

variable {G : SimpleGraph V} {l : V → V → ℝ}

/-- Every scalar is drawn once for a launch. The prepared table in
each bag remembers the whole scalar from the beginning of each
current run. This conclusion is simultaneous over scales and pairs. -/
theorem runs (T : Decomposition G n) (P : Pieces T k)
    (gc : G.Connected) (hl : Lengths G l) (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (v : Fin (n+1) → ℤ → V → ℝ)
    (zero : ∀ b (z : ℤ), Active (distance G l) (T.input b) (2^z) → ∀ x ∈ T.input b, v b z x = 0)
    (lip : ∀ b (z : ℤ), Active (distance G l) (T.input b) (2^z) →
      ∀ x y, |v b z x - v b z y| ≤ distance G l x y) :
    ∃ L : Law V, Fits (distance G l) h L ∧
      ∀ b (z : ℤ), Active (distance G l) (T.input b) (2^z) →
        ∀ x ∈ T.bag b, ∀ y ∈ T.bag b,
        let w := v (T.runStart (distance G l) (2^z) b) z
        2 * |w x - w y| / ((runCount k : ℝ) * (runCount k - 1)) ≤ L.cost x y := by
  classical
  let _ := hl.metric gc
  let d := distance G l
  let m := runCount k
  have hm : 1 < m := runCount_gt k
  have many : 2 * (4 * k.choose 2) + (Nat.factorial k)^2 < m := by
    unfold m runCount
    omega
  let B := (m : ℝ) - 1
  have hb : 0 < B := sub_pos.mpr (by exact_mod_cast hm)
  let u (b : Fin (n+1)) (z : ℤ) (x : V) := v (T.runStart d (2^z) b) z x / B
  -- There are only finitely many relevant scales. Bound the values
  -- instead by the diameter using a zero on the launching input.
  obtain ⟨r,hr⟩ := (Set.finite_range (fun p : V × V => d p.1 p.2 / B)).bddAbove
  let A := max 0 r
  have hA : 0 ≤ A := le_max_left ..
  have ha : 0 ≤ 1 / B := by positivity
  obtain ⟨t,ht⟩ := (Set.finite_range (fun x => |h x| + B * A)).bddAbove
  let M := max 0 t
  have cutoff (x) : |h x| + ((m : ℝ) - 1) * A ≤ M := le_max_of_le_right (ht ⟨x,rfl⟩)
  choose scales bound iffOn using T.active_scales P (geodesic_distance hl gc)
  let D (b : Fin (n+1)) := {f : Fin m → V → ℝ // ReflTransGen (Update (1/B) A) 0 f ∧
    ∀ z ∈ scales b, Records f (u b z)}
  let link (b : Fin (n+1)) (q : D b) (p : D (T.parent b)) :=
    ReflTransGen (Move M h (T.input b)) p.val q.val
  have root : D 0 := by
    refine ⟨0,.refl,?_⟩
    intro z hz
    have act := (iffOn 0 z).mp hz
    simp [Active,Decomposition.input] at act
  have child (b) (ne : b ≠ 0) (p : D (T.parent b)) : ∃ q : D b, link b q p := by
    let R := scales b ∩ scales (T.parent b)
    let S := scales b \ scales (T.parent b)
    have eq : R ∪ S = scales b := by ext; simp [R,S]
    have old (z) (hz : z ∈ R) : Records p.val (u b z) := by
      have prev := (mem_inter.mp hz).2
      have start := T.runStart_parent ne ((iffOn _ z).mp prev)
      simpa only [u,d,start] using p.property.2 z prev
    have fresh (z) (hz : z ∈ S) : Active d (T.input b) (2^z) ∧ T.runStart d (2^z) b = b := by
      obtain ⟨onNow,offBefore⟩ := mem_sdiff.mp hz
      have no : ¬ Active d (T.input (T.parent b)) (2^z) := mt (iffOn _ z).mpr offBefore
      exact ⟨(iffOn _ z).mp onNow,by rw [Decomposition.runStart,dite_eq_right ne,ite_eq_right no]⟩
    have vanish (z) (hz : z ∈ S) (x) (hx : x ∈ T.input b) : u b z x = 0 := by
      obtain ⟨onNow,start⟩ := fresh z hz
      simp only [u,start,zero b z onNow x hx,zero_div]
    have power (z) (hz : z ∈ S) (x y) : |u b z x - u b z y| ≤ 1 / B * dist x y := by
      obtain ⟨onNow,start⟩ := fresh z hz
      unfold u
      rw [start,← sub_div,abs_div,abs_of_pos hb,one_div,mul_comm,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (lip b z onNow x y) hb.le
    have mag (z) (hz : z ∈ S) (x) : |u b z x| ≤ A := by
      obtain ⟨y,hy⟩ := P.meets b ne
      have e := power z hz x y
      rw [vanish z hz y hy,sub_zero,one_div,mul_comm,← div_eq_mul_inv] at e
      exact e.trans (le_max_of_le_right (hr ⟨(x,y),rfl⟩))
    obtain ⟨g,hist,moves,keep⟩ := prepare (P.small b) many ha hA cutoff p.property.1
      R S (eq ▸ bound b) (u b) old vanish mag power
    rw [eq] at keep
    exact ⟨⟨g,hist,keep⟩,moves⟩
  obtain ⟨F,compatible⟩ := T.chooseAlong link root child
  have scale : B * (1 / B) ≤ 1 := by rw [mul_one_div,div_self hb.ne']
  obtain ⟨L,fit,keep⟩ := auxiliary T gc hl hh ha hA (Nat.zero_lt_of_lt hm)
    (le_max_left 0 t) scale cutoff (fun b => (F b).val) (fun b => (F b).property.1) compatible
  refine ⟨L,fit,?_⟩
  intro b z act x hx y hy
  obtain ⟨i,j,ne,pair⟩ := (F b).property.2 z ((iffOn b z).mpr act)
  have e := keep b i j ne (u b z) pair x hx y hy
  unfold u at e
  rw [← sub_div,abs_div,abs_of_pos hb,← mul_div_assoc,div_div,mul_comm B] at e
  exact e

#print axioms runCount_gt
#print axioms runs
end GNRS.Assembly.Slots
