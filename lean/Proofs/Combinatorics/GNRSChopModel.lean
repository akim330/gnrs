import Proofs.Combinatorics.GNRSChopCollar

/-!
# The clique in a component surviving many chops

Choose widely spaced marks in a large final piece. Lift a clique model
through the sequence of bands in reverse order, carrying a representative
near each mark. At every round one can prescribe a set accessible in
the parent for the next representatives. In the application this set is
the frontier from the preceding chop.

This is the mark argument for Klein–Plotkin–Rao chopping, in the form
of §3 of `Research/GNRSTerminalFlow.md`, specialized to ordinary graph
distances. The extra branch can always be taken to be one inner ball.
-/

noncomputable section
namespace GNRS.Chop
open SimpleGraph

variable {V : Type*} [MetricSpace V] {G : SimpleGraph V} {U W S : Set V}
  {a r : ℝ} {n : ℕ} {x : V}

/-- Successive choices on one branch of a partition tree. -/
inductive Steps (G : SimpleGraph V) (r : ℝ) : ℕ → Set V → Set V → Prop
  | zero (U : Set V) : Steps G r 0 U U
  | next {n : ℕ} {U W : Set V} {a : ℝ} {x : V} (D : Radial G U) (hx : x ∈ D.band a r)
      (rest : Steps G r n (cell G (D.band a r) x) W) : Steps G r (n+1) U W

lemma Steps.sub (p : Steps G r n U W) : W ⊆ U := by
  induction p with
  | zero => exact Set.Subset.rfl
  | next _ _ _ ih => exact fun _ h => (cell_sub _ _ _ (ih h)).1

/-- Keep representatives and their distances together with the branch sets. -/
structure Model (G : SimpleGraph V) (U S : Set V) {n : ℕ}
    (m : Fin n → V) (r : ℝ) where
  B : Fin n → Set V
  sub : ∀ i, B i ⊆ U
  conn : ∀ i, (G.induce (B i)).Connected
  disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  touch : ∀ i j, i ≠ j → Touch G (B i) (B j)
  rep : Fin n → V
  mem : ∀ i, rep i ∈ B i
  front : ∀ i, rep i ∈ S
  near : ∀ i, dist (m i) (rep i) ≤ 12 * n * r

theorem Model.minor {m : Fin n → V} (M : Model G U S m r) :
    Problem.Minor (⊤ : SimpleGraph (Fin n)) G :=
  ⟨M.B, M.conn, M.disj, fun i j e => M.touch i j e.ne⟩

/-- Given a model on the child frontier, enlarge its branches within
pairwise disjoint collars and prepend the inner ball. -/
lemma Radial.lift_model (D : Radial G U) (short : Short G r) (hr : 0 < r)
    (ha : 10 * r < a) (acc : Access G U S r) (m : Fin (n+1) → V)
    (hm : m 0 ∈ D.band a r)
    (apart : ∀ i j, i ≠ j → 24 * (n + 1 : ℝ) * r < dist (m i) (m j))
    (M : Model G (D.band a r) (D.front a) (fun i : Fin n => m i.succ) r) :
    Nonempty (Model G U S m r) := by
  obtain ⟨s₀, h₀, hs₀, hd₀⟩ := D.inner_mark short hr ha acc hm
  choose C hc hcon htouch hlow hrep using fun i => D.extend short hr ha acc (M.front i)
  choose s hs hs' using hrep
  let B := fun i => M.B i ∪ C i
  have sep (i) : Disjoint (D.inner a r) (B i) := by
    refine Set.disjoint_left.mpr ?_
    rintro v hv (h | h)
    · linarith only [hv.2, (M.sub i h).2.1, hr]
    · exact not_lt_of_ge (hc i h).2.1 hv.2
  have mixed (i j) : Disjoint (M.B i) (C j) :=
    Set.disjoint_left.mpr fun _ h h' => not_lt_of_ge (M.sub i h).2.1 (hc j h').2.2.1
  have sepC (i j) (ne : i ≠ j) : Disjoint (C i) (C j) := by
    refine Set.disjoint_left.mpr ?_
    intro v hi hj
    have bound (k) (h : v ∈ C k) : dist (m (Fin.succ k)) v ≤ 12 * n * r + 8 * r :=
      (dist_triangle _ (M.rep k) _).trans (add_le_add (M.near k) (hc k h).2.2.2)
    have far := apart i.succ j.succ (Fin.succ_injective _ |>.ne ne)
    have ht := dist_triangle_right (m i.succ) (m j.succ) v
    linarith only [far, ht, bound i hi, bound j hj, hr]
  have side (i) : Touch G (B i) (D.inner a r) :=
    (hlow i).mono Set.subset_union_right Set.Subset.rfl
  refine ⟨⟨Fin.cases (D.inner a r) B, ?_, ?_, ?_, ?_, Fin.cases s₀ s, ?_, ?_, ?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact fun _ h => h.1
    | succ i => exact Set.union_subset (fun _ h => (M.sub i h).1) (fun _ h => (hc i h).1)
  · intro i
    cases i using Fin.cases with
    | zero => exact D.sublevel (show 0 < a - 6 * r by linarith only [hr, ha])
    | succ i =>
      obtain ⟨v, hv, w, hw, e⟩ := htouch i
      rw [Set.mem_singleton_iff] at hv
      subst v
      exact connected_induce_union (M.conn i).preconnected (hcon i).preconnected (M.mem i) hw e
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · exact fun _ => sep _
    · exact fun _ => (sep _).symm
    · rename_i i j
      intro h
      have ne := fun he : i = j => h (congrArg Fin.succ he)
      change Disjoint (B i) (B j)
      exact Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_right.mpr ⟨M.disj i j ne, mixed i j⟩,
         Set.disjoint_union_right.mpr ⟨(mixed j i).symm, sepC i j ne⟩⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · exact fun _ => (side _).symm
    · exact fun _ => side _
    · rename_i i j
      exact fun h => (M.touch i j (fun he => h (congrArg Fin.succ he))).mono
        Set.subset_union_left Set.subset_union_left
  · exact Fin.cases h₀ fun i => Or.inr (hs i)
  · exact Fin.cases hs₀ hs'
  · intro i
    rw [Nat.cast_add, Nat.cast_one]
    cases i using Fin.cases with
    | zero =>
      change dist (m 0) s₀ ≤ _
      linarith only [hd₀, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr.le]
    | succ i =>
      change dist (m i.succ) (s i) ≤ _
      have h₁ : dist (m i.succ) (M.rep i) ≤ 12 * n * r := M.near i
      linarith only [h₁, dist_triangle (m i.succ) (M.rep i) (s i), (hc i (hs i)).2.2.2, hr]

/-- A large final set forces every preceding band well away from
the root, even when intrinsic routes in the parents are very long. -/
def Wide (W : Set V) (r : ℝ) : Prop :=
  ∃ y ∈ W, ∃ z ∈ W, 22 * r < dist y z

lemma Radial.high (D : Radial G U) (sub : W ⊆ D.band a r) (wide : Wide W r) :
    10 * r < a := by
  obtain ⟨y, hy, z, hz, d⟩ := wide
  have sy := sub hy
  have sz := sub hz
  linarith only [d, sy.2.2, sz.2.2, D.root_dist sy.1, D.root_dist sz.1,
    dist_triangle_right y z D.root]

/-- The induction is over the actual sequence of chops. It needs no
global bound on the number of connected components created by a cut. -/
lemma Steps.make_model (p : Steps G r n U W) (short : Short G r) (hr : 0 < r)
    (wide : Wide W r) (acc : Access G U S r) (m : Fin n → V)
    (hm : ∀ i, m i ∈ W)
    (apart : ∀ i j, i ≠ j → 24 * n * r < dist (m i) (m j)) :
    Nonempty (Model G U S m r) := by
  induction p generalizing S with
  | zero =>
    exact ⟨⟨(fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
      (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩⟩
  | @next n U W a x D hx rest ih =>
    have sub : W ⊆ D.band a r := rest.sub.trans (cell_sub _ _ _)
    have ha := D.high sub wide
    simp only [Nat.cast_add, Nat.cast_one] at apart
    obtain ⟨M⟩ := ih wide (D.access (by linarith only [hr, ha])) (fun i => m i.succ)
      (fun i => hm i.succ) (fun i j h => by
        have := apart i.succ j.succ ((Fin.succ_injective _).ne h)
        linarith only [this, hr])
    exact D.lift_model short hr ha acc m (sub (hm 0)) apart
      { M with sub := fun i => (M.sub i).trans (cell_sub _ _ _) }

#print axioms Steps.sub
#print axioms Model.minor
#print axioms Radial.lift_model
#print axioms Radial.high
#print axioms Steps.make_model

end GNRS.Chop
