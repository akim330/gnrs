import Proofs.Combinatorics.GNRSMinorSize
import Proofs.Combinatorics.GNRSHereditary
import Proofs.Combinatorics.GNRSExtendShortest

/-!
# Large clique models and geodesic deletion

The surface argument in §11 deletes a set covered by a fixed number
of ambient shortest paths **for every choice of positive lengths**.
This quantifier can be used to bound the clique minors of the host,
without a separate minor bound for the original surface class.

Given a clique model, choose one weighting in which distances between
points of distinct branches are in the half-open interval `[R,2R)`.
A shortest walk is isometric to a subset of a line and therefore meets
at most two branches. No allocation of unmodeled vertices is needed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Geodesic
open SimpleGraph Problem

variable {V I : Type*} {G : SimpleGraph V} {B : I → Set V} {R : ℝ}

/-- Unit weights within each branch. Every other edge is expensive,
including any edge that leaves the union of the branches. -/
def price (B : I → Set V) (R : ℝ) (x y : V) : ℝ :=
  if ∃ i, x ∈ B i ∧ y ∈ B i then 1 else R

lemma positive (G : SimpleGraph V) (B : I → Set V) (hR : 0 < R) :
    Lengths G (price B R) := by
  constructor
  · intro x y _
    unfold price
    split
    · exact one_pos
    · exact hR
  · intro x y _
    unfold price
    rw [show (∃ i, x ∈ B i ∧ y ∈ B i) ↔ (∃ i, y ∈ B i ∧ x ∈ B i)
      by simp only [and_comm]]

variable [Fintype V] (gc : G.Connected)
  (hc : ∀ i, (G.induce (B i)).Connected)
  (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
  (ht : ∀ i j, (⊤ : SimpleGraph I).Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)

include gc hd in
/-- The function equal to `R` on one branch and zero elsewhere is
nonexpanding. This controls even routes through unlabeled vertices. -/
lemma lower (hR : 0 < R) {i j : I} (ne : i ≠ j)
    {x y : V} (hx : x ∈ B i) (hy : y ∈ B j) : R ≤ distance G (price B R) x y := by
  let u (z : V) := if z ∈ B i then R else 0
  have h (v w : V) : u v - u w ≤ price B R v w := by
    unfold price
    split
    · rename_i H
      obtain ⟨a, hv, hw⟩ := H
      by_cases e : i = a
      · subst a
        simp [u,hv,hw]
      · have h1 : v ∉ B i := fun f => Set.disjoint_left.mp (hd i a e) f hv
        have h2 : w ∉ B i := fun f => Set.disjoint_left.mp (hd i a e) f hw
        simp [u,h1,h2]
    · unfold u
      split_ifs <;> linarith
  have hy' : y ∉ B i := fun f => Set.disjoint_left.mp (hd i j ne) f hy
  have hu := (positive G B hR).of_edges gc (D := fun a b => u a - u b)
    (fun _ => sub_self _) (fun _ _ _ => by linarith) (fun v w _ => h v w) x y
  simpa [u,hx,hy'] using hu

include gc hc in
/-- Within each branch, compare with its own unit-weight intrinsic
metric. This estimate has no dependence on the crossing price. -/
lemma within (hR : 0 < R) (i : I) (x y : B i) :
    distance G (price B R) x y ≤ distance (G.induce (B i)) (fun _ _ => 1) x y := by
  have unit : Lengths (G.induce (B i)) (fun _ _ => 1) :=
    ⟨fun _ _ _ => one_pos, fun _ _ _ => rfl⟩
  have hl := positive G B hR
  apply unit.of_edges (hc i) (fun a => hl.dist_zero gc a.val)
    (fun a b c => hl.triangle gc a.val b.val c.val)
  intro v w e
  apply (hl.dist_le_edge gc (show G.Adj v.val w.val from e)).trans
  exact (ite_eq_left (show ∃ j, v.val ∈ B j ∧ w.val ∈ B j from
    ⟨i,v.property,w.property⟩)).le

variable [Fintype I]

include gc hc hd ht in
/-- Make the model points from different branches almost equidistant
simultaneously, with strictly positive lengths on the same host. -/
theorem separated : ∃ (l : V → V → ℝ) (R : ℝ), Lengths G l ∧ 0 < R ∧
    ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j,
      R ≤ distance G l x y ∧ distance G l x y < 2 * R := by
  let f (t : Σ i, B i × B i) := distance (G.induce (B t.1)) (fun _ _ => 1) t.2.1 t.2.2
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  let R := 2 * max 0 M + 1
  have hR : 0 < R := by unfold R; positivity
  have hl := positive G B hR
  have inside (i) (x y : V) (hx : x ∈ B i) (hy : y ∈ B i) :
      distance G (price B R) x y ≤ M := by
    apply (within gc hc hR i ⟨x,hx⟩ ⟨y,hy⟩).trans
    exact hM (Set.mem_range_self (f := f) ⟨i,⟨x,hx⟩,⟨y,hy⟩⟩)
  refine ⟨_, R, hl, hR, ?_⟩
  intro i j ne x hx y hy
  refine ⟨lower gc hd hR ne hx hy, ?_⟩
  obtain ⟨v,hv,w,hw,e⟩ := ht i j ((top_adj _ _).mpr ne)
  have step : price B R v w ≤ R := by
    unfold price
    split
    · unfold R
      linarith only [le_max_left (0 : ℝ) M]
    · exact le_rfl
  have h : 2 * M + R < 2 * R := by unfold R; linarith only [le_max_right (0 : ℝ) M]
  linarith only [inside i x v hx hv, inside j w y hw hy, (hl.dist_le_edge gc e).trans step,
    hl.triangle gc x v y, hl.triangle gc v w y, h]

/-- The diameter of three points on a line is the sum of the
two shorter separations. The strict upper bound excludes this. -/
lemma no_triple {x y z : ℝ} (a : R ≤ |x - y| ∧ |x - y| < 2 * R)
    (b : R ≤ |x - z| ∧ |x - z| < 2 * R)
    (c : R ≤ |y - z| ∧ |y - z| < 2 * R) : False := by
  rw [le_abs, abs_lt] at a b c
  rcases a.1 with h | h <;> rcases b.1 with k | k <;> rcases c.1 with r | r <;>
    linarith only [h,k,r,a.2.1,a.2.2,b.2.1,b.2.2,c.2.1,c.2.2]

/-- All branches met by one walk, with arbitrary repeated visits. -/
def hits (B : I → Set V) {a b : V} (p : G.Walk a b) :=
  Finset.univ.filter (fun i => ∃ x ∈ B i, x ∈ p.support)

include gc in
theorem two {l : V → V → ℝ} (hl : Lengths G l)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j,
      R ≤ distance G l x y ∧ distance G l x y < 2 * R)
    {a b : V} {p : G.Walk a b} (hp : Signed.Minimizes l p) :
    (hits B p).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨x,hx,hxp⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨y,hy,hyp⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨z,hz,hzp⟩ := (Finset.mem_filter.mp hk).2
  apply no_triple (R := R) (x := distance G l a x) (y := distance G l a y)
    (z := distance G l a z)
  · rw [Extend.shortest_line gc hl hp hxp hyp]
    exact sep _ _ ij _ hx _ hy
  · rw [Extend.shortest_line gc hl hp hxp hzp]
    exact sep _ _ ik _ hx _ hz
  · rw [Extend.shortest_line gc hl hp hyp hzp]
    exact sep _ _ jk _ hy _ hz

#print axioms positive
#print axioms lower
#print axioms within
#print axioms separated
#print axioms no_triple
#print axioms two

end GNRS.Geodesic
