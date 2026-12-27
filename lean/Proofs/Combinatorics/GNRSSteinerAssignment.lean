import Proofs.Combinatorics.GNRSSteinerDetour

/-!
# A finite deterministic terminal assignment

Choose a positive starting scale below every positive terminal
distance. At the other end of the finite sequence of stages the scale
strictly exceeds every radius. The induction constructs the assignments
forward and verifies their distance estimates while unwinding. There is
no assumption on the aspect ratio of the input.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ}
  {K U : Set V} {r : V → ℝ} {b d : ℝ} {t : ℕ}
  {P : Parameters b t} {f : V → K}

/-- Unwind one or more remaining scales. At the last scale the
invariant `far` forces the unassigned set to be empty. -/
theorem Ready.complete (gc : G.Connected) (hl : Lengths G l)
    (hr : Nearest G l K r) (sc : Scattering G l b t)
    (n : ℕ) (bound : ∀ x, r x < P.q ^ n * d) (hd : 0 < d)
    (H : Ready G l K r P d U f) :
    ∃ φ : V → K, Final G l r P φ ∧ (∀ x ∉ U, φ x = f x) ∧
      Single G l r P d U φ ∧ Short G l r P U φ := by
  induction n generalizing d U f with
  | zero =>
    have empty : U = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      (show r x < d by simpa using bound x).not_ge (H.far x hx)
    subst U
    exact ⟨f, ⟨H.toLabeled, fun x => H.radius x (Set.notMem_empty x)⟩, fun _ _ => rfl,
      fun _ _ p h => False.elim (h _ p.start_mem_support),
      fun _ _ p h => False.elim (h _ p.start_mem_support)⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := sc U d hd
    obtain ⟨W, g, u, h⟩ := H.rounds gc hl hd hc P.n
    have ready := h.advance gc hl hd hr hc H
    have size (x) : r x < P.q ^ n * (P.q * d) := by
      simpa only [pow_succ, mul_assoc] using bound x
    obtain ⟨φ, F, agree, single, short⟩ := ih size (mul_pos P.q_pos hd) ready
    refine ⟨φ, F, ?_, h.single gc hl hd hr hc F agree ready.far,
      h.short gc hl hd hr hc H F agree single short⟩
    exact fun x hx => (agree x (mt (@h.sub x) hx)).trans (h.old x hx).1

/-- Minimize a strictly positive auxiliary radius. Its value at
terminals can be arbitrary and positive, covering the case `K = V`. -/
theorem Nearest.first_scale (gc : G.Connected) (hl : Lengths G l)
    (hr : Nearest G l K r) : ∃ d : ℝ, 0 < d ∧ ∀ x ∉ K, d ≤ r x := by
  let _ := gc.nonempty
  let a := fun x => if x ∈ K then (1 : ℝ) else r x
  obtain ⟨v, _, h⟩ := exists_min_image (univ : Finset V) a univ_nonempty
  refine ⟨a v, ?_, fun x hx => ?_⟩
  · by_cases hv : v ∈ K
    · simp [a, hv]
    · simpa [a, hv] using hr.pos gc hl hv
  · simpa only [a, ite_eq_right hx] using h x (mem_univ _)

/-- Assign just the terminals, each to itself. -/
theorem initial (gc : G.Connected) (hl : Lengths G l) (hk : K.Nonempty)
    (hr : Nearest G l K r) (P : Parameters b t) :
    ∃ (d : ℝ) (f : V → K), 0 < d ∧ Ready G l K r P d Kᶜ f := by
  obtain ⟨d, hd, far⟩ := hr.first_scale gc hl
  let f : V → K := fun x => if hx : x ∈ K then ⟨x, hx⟩ else hk.to_subtype.some
  have fixed (a : K) : f a = a := by simp [f, a.property]
  have back (x) (hx : x ∉ Kᶜ) : (f x : V) = x := by
    have h : x ∈ K := by simpa using hx
    simp [f, h]
  refine ⟨d, f, hd, ⟨⟨fun a => ⟨by simp, fixed a⟩, ?_⟩, far, ?_, ?_⟩⟩
  · intro x hx
    rw [back x hx]
    exact ⟨.nil, by simpa [Inside] using hx⟩
  · intro x hx
    rw [back x hx, hl.dist_zero gc]
    exact div_nonneg (mul_nonneg P.L_nonneg hd.le) P.q_pos.le
  · intro x hx
    rw [back x hx, hl.dist_zero gc]
    exact mul_nonneg P.L_nonneg (hr.nonneg gc hl x)

/-- The assignment and its local guarantee on terminal-free walks,
valid with the same constants for every terminal set. -/
theorem assignment (gc : G.Connected) (hl : Lengths G l) (hk : K.Nonempty)
    (hr : Nearest G l K r) (P : Parameters b t) (sc : Scattering G l b t) :
    ∃ f : V → K, Final G l r P f ∧ Short G l r P Kᶜ f := by
  let _ := gc.nonempty
  obtain ⟨d, f, hd, H⟩ := initial gc hl hk hr P
  obtain ⟨v, _, hv⟩ := exists_max_image (univ : Finset V) r univ_nonempty
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r v / d)
    (show 1 < P.q by linarith only [P.q_big])
  have bound (x) : r x < P.q ^ n * d := (hv _ (mem_univ _)).trans_lt ((div_lt_iff₀ hd).mp hn)
  obtain ⟨φ, F, _, _, short⟩ := H.complete gc hl hr sc n bound hd
  exact ⟨φ, F, short⟩

#print axioms Ready.complete
#print axioms Nearest.first_scale
#print axioms initial
#print axioms assignment

end GNRS.Steiner
