import Proofs.Combinatorics.GNRSWidthRecording

/-!
# Proxies for interpolated levels

A point representing a desired level at a true vertex must cover a
ball there. At discrepancy zero we use the vertex itself, so in
particular both endpoints of the interpolation are represented
exactly. We choose a single proxy per vertex even if several
different shortest paths pass through it.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

  {p : P.X} {x y v : V} {r u : ℝ} {z : ℤ}

/-- Approximation and incidence data at the chosen scale. -/
structure Proxy (x : V) (u : ℝ) (p : P.X) : Prop where
  pad : ∀ v, distance G l x v ≤ P.R p → v ∈ P.cell p
  low : 100 * coverBound k * P.R p ≤ |u - h x|
  high : |u - h x| ≤ 200 * coverBound k * P.R p
  err : |P.H p - u| ≤ a / 200 * P.R p
  exact_of_eq : u = h x → p = .inl x

variable [Fintype V]

variable {P} in
theorem Proxy.mem (proxy : P.Proxy x u p) : x ∈ P.cell p :=
  proxy.pad x ((P.hl.dist_zero P.gc x).trans_le (P.R_nonneg p))

/-- Realize a nonzero discrepancy at its chosen scale. -/
theorem marker (hz : z ∈ P.levels)
    (lo : 100 * coverBound k * (2 : ℝ)^z ≤ |u - h x|)
    (hi : |u - h x| ≤ 200 * coverBound k * (2 : ℝ)^z) :
    ∃ p : P.X, P.R p = (2 : ℝ)^z ∧ P.Proxy x u p := by
  let R := (2 : ℝ)^z
  have hr : 0 < R := by unfold R; positivity
  have hm : (0 : ℝ) < coverBound k := zero_lt_one.trans_le (cover_pos k)
  obtain ⟨C, hc, pad⟩ := (P.cover z).pad x
  have hx := pad x ((P.hl.dist_zero P.gc x).trans_le hr.le)
  have motion : |h x - h ((P.cover z).center C)| ≤ coverBound k * R :=
    (P.lip _ _).trans ((P.cover z).diam _ hc _ hx _ ((P.cover z).mem _ hc))
  obtain ⟨j, hj, err⟩ :=
    indices_approx k ((P.cover z).color C) P.pos P.small hr motion lo hi
  let m : P.Mark := ⟨(z, C, j), P.entry.mpr ⟨hz, hc, hj⟩⟩
  refine ⟨.inr m, rfl, pad, lo, hi, err, ?_⟩
  intro eq
  rw [eq, sub_self, abs_zero] at lo
  exact (not_lt_of_ge lo (by positivity)).elim

/-- At equality the true point records the entire zero ball. -/
theorem original (x : V) : P.Proxy x (h x) (.inl x) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro v hv
    change distance G l x v ≤ 0 at hv
    exact (P.hl.eq_of_zero P.gc (hv.antisymm (P.hl.dist_nonneg P.gc _ _))).symm
  · simp [R]
  · simp [R]
  · simp [H, R]

/-- Choose the interpolation proxy at every vertex. -/
theorem proxies (x y : V) :
    ∃ f : V → P.X, ∀ v, P.Proxy v (linear (distance G l) h x y v) (f v) := by
  apply Classical.axiomOfChoice
  intro v
  by_cases eq : linear (distance G l) h x y v = h v
  · rw [eq]
    exact ⟨_, P.original v⟩
  · obtain ⟨_, hz, lo, hi⟩ := P.include_scales.path x y v (abs_pos.mpr (sub_ne_zero.mpr eq))
    obtain ⟨p, _, hp⟩ := P.marker hz lo hi
    exact ⟨p, hp⟩

include P

theorem linear_left (x y : V) : linear (distance G l) h x y x = h x := by
  simp [linear, P.hl.dist_zero P.gc]

theorem linear_right (x y : V) : linear (distance G l) h x y y = h y := by
  by_cases e : x = y
  · rw [e, P.linear_left]
  unfold linear
  rw [div_mul_cancel₀ _ (P.hl.dist_pos P.gc e).ne']
  ring

#print axioms Proxy
#print axioms Proxy.mem
#print axioms marker
#print axioms original
#print axioms proxies
#print axioms linear_left
#print axioms linear_right

end GNRS.Width.Display
