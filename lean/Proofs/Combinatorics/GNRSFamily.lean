module

public import Proofs.Combinatorics.GNRSTheorem

/-!
# The GNRS theorem for minor-closed families, with zero lengths allowed

This is the form of the statement proposed in pull request 11491 of
google-deepmind/formal-conjectures. The definitions of `walkLength`,
`weightedDist`, `IsMinor`, `l1Dist`, `MinorClosed` and `HasL1Distortion`
have the same content as the ones there.
They are adapted from that pull request (Apache 2.0, The Formal Conjectures
Authors).

`GNRS.gnrs` requires positive edge lengths. To allow length zero, add a small
`ε` to every length and embed the new metric. Then send every vertex to the
image of one fixed representative of its class at distance zero. Between
different classes the new distance is at most twice the old one when `ε` is
small, so the constant is multiplied by two.
-/

@[expose] public section

namespace GNRS.Family

/-- The length of a walk with respect to an edge-length function. -/
def walkLength {V : Type*} {G : SimpleGraph V} (len : V → V → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => len u v + walkLength len p

/-- Shortest-path distance for a nonnegative symmetric length function. -/
noncomputable def weightedDist {V : Type*} (G : SimpleGraph V) (len : V → V → ℝ)
    (u v : V) : ℝ :=
  sInf {r | ∃ w : G.Walk u v, walkLength len w = r}

/-- `H` is a minor of `G` when its vertices are represented by disjoint connected branch sets. -/
def IsMinor {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ branch : W → Set V,
    (∀ w, (branch w).Nonempty) ∧
      (∀ w, (G.induce (branch w)).Connected) ∧
        (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (branch w₁) (branch w₂)) ∧
          ∀ w₁ w₂, H.Adj w₁ w₂ →
            ∃ v₁ ∈ branch w₁, ∃ v₂ ∈ branch w₂, G.Adj v₁ v₂

/-- The ℓ₁ distance on a finite-dimensional real coordinate space. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i, |x i - y i|

/-- A family of finite graphs is minor-closed. -/
def MinorClosed (F : ∀ n, Set (SimpleGraph (Fin n))) : Prop :=
  ∀ ⦃m n : ℕ⦄ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    G ∈ F n → IsMinor H G → H ∈ F m

/-- A map into a finite-dimensional ℓ₁ space has distortion at most `D`. -/
def HasL1Distortion {V : Type*} (G : SimpleGraph V) (len : V → V → ℝ) (D : ℝ) : Prop :=
  ∃ (d : ℕ) (f : V → Fin d → ℝ),
    ∀ u v, weightedDist G len u v ≤ l1Dist (f u) (f v) ∧
      l1Dist (f u) (f v) ≤ D * weightedDist G len u v

section Distance

variable {V : Type*} {G : SimpleGraph V} {len : V → V → ℝ}

theorem walkLength_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkLength len (p.append q) = walkLength len p + walkLength len q := by
  induction p with
  | nil => simp [walkLength]
  | cons h p ih => simp [walkLength, ih, add_assoc]

theorem walkLength_nonneg (pos : ∀ u v, 0 ≤ len u v) {u v : V} (p : G.Walk u v) :
    0 ≤ walkLength len p := by
  induction p with
  | nil => simp [walkLength]
  | cons h p ih => exact add_nonneg (pos _ _) ih

theorem walkLength_reverse (symm : ∀ u v, len u v = len v u) {u v : V} (p : G.Walk u v) :
    walkLength len p.reverse = walkLength len p := by
  induction p with
  | nil => simp [walkLength]
  | @cons a b c h p ih =>
    simp [walkLength, walkLength_append, ih, symm b a, add_comm]

/-- Adding `ε` to each edge adds `ε` for every step of the walk. -/
theorem walkLength_add (ε : ℝ) {u v : V} (p : G.Walk u v) :
    walkLength (fun x y => len x y + ε) p = walkLength len p + ε * p.length := by
  induction p with
  | nil => simp [walkLength]
  | cons h p ih =>
    simp only [walkLength, ih, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- The walk length here is the walk cost used in `GNRS.gnrs`. -/
theorem walkLength_eq_cost {u v : V} (p : G.Walk u v) :
    walkLength len p = Signed.cost len p := by
  induction p with
  | nil => simp [walkLength, Signed.cost]
  | cons h p ih => simp [walkLength, Signed.cost, ih]

theorem weightedDist_eq (G : SimpleGraph V) (len : V → V → ℝ) :
    weightedDist G len = Problem.distance G len := by
  funext u v
  unfold weightedDist Problem.distance
  congr 1
  ext r
  simp [walkLength_eq_cost]

theorem dist_le (pos : ∀ u v, 0 ≤ len u v) {u v : V} (p : G.Walk u v) :
    weightedDist G len u v ≤ walkLength len p :=
  csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact walkLength_nonneg pos q⟩ ⟨p, rfl⟩

/-- A lower bound for all walks is a lower bound for the distance. -/
theorem le_dist (conn : G.Connected) {u v : V} {r : ℝ}
    (h : ∀ p : G.Walk u v, r ≤ walkLength len p) : r ≤ weightedDist G len u v := by
  obtain ⟨p⟩ := conn.preconnected u v
  exact le_csInf ⟨_, p, rfl⟩ (by rintro _ ⟨q, rfl⟩; exact h q)

theorem dist_nonneg' (pos : ∀ u v, 0 ≤ len u v) (conn : G.Connected) (u v : V) :
    0 ≤ weightedDist G len u v :=
  le_dist conn fun p => walkLength_nonneg pos p

theorem dist_self' (pos : ∀ u v, 0 ≤ len u v) (conn : G.Connected) (u : V) :
    weightedDist G len u u = 0 :=
  le_antisymm (by simpa [walkLength] using dist_le pos (.nil : G.Walk u u))
    (dist_nonneg' pos conn u u)

theorem dist_symm (pos : ∀ u v, 0 ≤ len u v) (symm : ∀ u v, len u v = len v u)
    (conn : G.Connected) (u v : V) : weightedDist G len u v = weightedDist G len v u := by
  have half (a b : V) : weightedDist G len a b ≤ weightedDist G len b a :=
    le_dist conn fun p => (dist_le pos p.reverse).trans_eq (walkLength_reverse symm p)
  exact le_antisymm (half u v) (half v u)

theorem dist_triangle' (pos : ∀ u v, 0 ≤ len u v) (conn : G.Connected) (u v w : V) :
    weightedDist G len u w ≤ weightedDist G len u v + weightedDist G len v w := by
  rw [← sub_le_iff_le_add]
  refine le_dist conn fun p => ?_
  rw [sub_le_comm]
  refine le_dist conn fun q => ?_
  rw [sub_le_iff_le_add', ← walkLength_append]
  exact dist_le pos _

/-- Some walk is shorter than any number above the distance. -/
theorem exists_walk (conn : G.Connected) {u v : V} {r : ℝ} (h : weightedDist G len u v < r) :
    ∃ p : G.Walk u v, walkLength len p < r := by
  obtain ⟨q⟩ := conn.preconnected u v
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_lt_of_csInf_lt
    (s := {r | ∃ w : G.Walk u v, walkLength len w = r}) ⟨_, q, rfl⟩ h
  exact ⟨p, hp⟩

/-- Vertices at distance zero have the same distances to all others. -/
theorem dist_congr (pos : ∀ u v, 0 ≤ len u v) (symm : ∀ u v, len u v = len v u)
    (conn : G.Connected) {u u' v v' : V} (hu : weightedDist G len u u' = 0)
    (hv : weightedDist G len v v' = 0) : weightedDist G len u v = weightedDist G len u' v' := by
  have a := dist_triangle' pos conn u u' v
  have b := dist_triangle' pos conn u' v' v
  have c := dist_triangle' pos conn u' u v'
  have d := dist_triangle' pos conn u v v'
  rw [dist_symm pos symm conn v' v] at b
  rw [dist_symm pos symm conn u' u] at c
  linarith

/-- One small `ε` at most doubles every positive distance. -/
theorem exists_small [Finite V] (conn : G.Connected) :
    ∃ ε > 0, ∀ u v, 0 < weightedDist G len u v →
      ∃ p : G.Walk u v, walkLength len p + ε * p.length ≤ 2 * weightedDist G len u v := by
  have one (z : V × V) : ∃ δ > 0, 0 < weightedDist G len z.1 z.2 →
      ∃ p : G.Walk z.1 z.2, walkLength len p + δ * p.length ≤ 2 * weightedDist G len z.1 z.2 := by
    by_cases h : 0 < weightedDist G len z.1 z.2
    · obtain ⟨p, hp⟩ := exists_walk conn (by linarith : weightedDist G len z.1 z.2 <
        3 / 2 * weightedDist G len z.1 z.2)
      refine ⟨weightedDist G len z.1 z.2 / (2 * (p.length + 1)), by positivity, fun _ => ⟨p, ?_⟩⟩
      have : weightedDist G len z.1 z.2 / (2 * (p.length + 1)) * p.length ≤
          weightedDist G len z.1 z.2 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose δ hδ small using one
  have := conn.nonempty
  obtain ⟨z, hz⟩ := Finite.exists_min δ
  refine ⟨δ z, hδ z, fun u v h => ?_⟩
  obtain ⟨p, hp⟩ := small (u, v) h
  have := mul_le_mul_of_nonneg_right (hz (u, v)) (Nat.cast_nonneg (α := ℝ) p.length)
  exact ⟨p, by linarith⟩

end Distance

/-- An embedding in the sense of `GNRS.gnrs`, with coordinates renamed to `Fin d`. -/
theorem embeds_fin {V : Type*} {d : V → V → ℝ} {C : ℝ} (h : Problem.Embeds d C) :
    ∃ (k : ℕ) (f : V → Fin k → ℝ),
      ∀ u v, d u v ≤ l1Dist (f u) (f v) ∧ l1Dist (f u) (f v) ≤ C * d u v := by
  obtain ⟨ι, _, f, hf⟩ := h
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun v i => f v (e.symm i), fun u v => ?_⟩
  have : l1Dist (fun i => f u (e.symm i)) (fun i => f v (e.symm i)) = dist (f u) (f v) := by
    rw [PiLp.dist_eq_of_L1]
    exact e.symm.sum_comp fun i => |f u i - f v i|
  rw [this]
  exact hf u v

/-- **The GNRS theorem for families.** Every proper minor-closed family of finite graphs
embeds into ℓ₁ with distortion bounded by a constant depending only on the family.
Edge lengths may be zero. -/
theorem gnrs_family (F : ∀ n, Set (SimpleGraph (Fin n))) (hF : MinorClosed F)
    (hproper : ∃ m, ∃ H : SimpleGraph (Fin m), H ∉ F m) :
    ∃ D : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ F n → G.Connected →
      ∀ len : Fin n → Fin n → ℝ,
        (∀ u v, 0 ≤ len u v) → (∀ u v, len u v = len v u) →
          HasL1Distortion G len D := by
  obtain ⟨m, H, hH⟩ := hproper
  obtain ⟨C, C1, hC⟩ := GNRS.gnrs.{0,0} (Fin m) H
  refine ⟨C * 2, fun n G hG conn len pos symm => ?_⟩
  have free : ¬ Problem.Minor H G := fun ⟨B, c, d, a⟩ =>
    hH (hF G H hG ⟨B, fun w => Set.nonempty_coe_sort.mp (c w).nonempty, c, d, a⟩)
  obtain ⟨ε, ε0, small⟩ := exists_small (len := len) conn
  have pos' : ∀ u v, 0 ≤ len u v + ε := fun u v => add_nonneg (pos u v) ε0.le
  obtain ⟨k, f, hf⟩ := embeds_fin (hC (Fin n) G conn free (fun x y => len x y + ε)
    ⟨fun x y _ => add_pos_of_nonneg_of_pos (pos x y) ε0, fun x y _ => by rw [symm x y]⟩)
  rw [← weightedDist_eq] at hf
  -- One representative for each class of vertices at distance zero.
  let S : Setoid (Fin n) :=
    { r := fun u v => weightedDist G len u v = 0
      iseqv := ⟨dist_self' pos conn, fun h => (dist_symm pos symm conn _ _).trans h,
        fun {u v w} h h' => le_antisymm
          ((dist_triangle' pos conn u v w).trans_eq (by rw [h, h', add_zero]))
          (dist_nonneg' pos conn u w)⟩ }
  let r (v : Fin n) : Fin n := (Quotient.mk S v).out
  have hr (v) : weightedDist G len v (r v) = 0 :=
    (dist_symm pos symm conn _ _).trans (Quotient.mk_out (s := S) v)
  refine ⟨k, fun v => f (r v), fun u v => ?_⟩
  rw [dist_congr pos symm conn (hr u) (hr v)]
  rcases (dist_nonneg' pos conn (r u) (r v)).eq_or_lt with zero | far
  · have same : r u = r v := by
      have : weightedDist G len u v = 0 :=
        (dist_congr pos symm conn (hr u) (hr v)).trans zero.symm
      exact congrArg Quotient.out (Quotient.sound (s := S) this)
    simp only [same, dist_self' pos conn]
    simp [l1Dist]
  · obtain ⟨lo, hi⟩ := hf (r u) (r v)
    obtain ⟨p, hp⟩ := small _ _ far
    have up : weightedDist G (fun x y => len x y + ε) (r u) (r v) ≤
        2 * weightedDist G len (r u) (r v) :=
      (dist_le pos' p).trans ((walkLength_add ε p).trans_le hp)
    have down : weightedDist G len (r u) (r v) ≤
        weightedDist G (fun x y => len x y + ε) (r u) (r v) :=
      le_dist conn fun q => (dist_le pos q).trans (by
        rw [walkLength_add]
        exact le_add_of_nonneg_right (by positivity))
    refine ⟨down.trans lo, hi.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left up (zero_le_one.trans C1)

end GNRS.Family
