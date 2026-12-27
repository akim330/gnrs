import Proofs.Combinatorics.GNRSSteinerCharge

/-!
# Scattering input and data for terminal assignments

We use the connected scattering hypothesis in the form of
`Research/GNRSTerminalContractions.md`, following Filtser and Chang,
Conroy, Le, Milenković, Solomon and Than. An induced graph need not be
connected. Writing walks in the host and requiring their vertices to
belong to `U` avoids any convention for distances across components.

Weak diameters in the whole host suffice. No upper bound on an
individual replacement edge beyond the cost of the walk is needed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {K U : Set V} {r : V → ℝ} {b d : ℝ} {t : ℕ}

/-- Cluster names are vertices. On `U`, equality of names is the
partition relation. The set `I` bounds distinct names, with arbitrary
repetitions along the replacement walk. -/
structure Scatters (G : SimpleGraph V) (l : V → V → ℝ) (U : Set V)
    (b : ℝ) (t : ℕ) (d : ℝ) (c : V → V) : Prop where
  link : ∀ x ∈ U, ∀ y ∈ U, c x = c y →
    ∃ p : G.Walk x y, Inside {z | z ∈ U ∧ c z = c x} p
  diam : ∀ x ∈ U, ∀ y ∈ U, c x = c y → distance G l x y ≤ d
  route : ∀ x y (p : G.Walk x y), Inside U p → Signed.cost l p ≤ d →
    ∃ (s : G.Walk x y) (I : Finset V), Inside U s ∧ Signed.cost l s ≤ b * d ∧
      I.card ≤ t ∧ ∀ z ∈ s.support, c z ∈ I

/-- The only graph-class input. It applies to every unassigned set
with the same constants, and at arbitrary positive scales. -/
def Scattering (G : SimpleGraph V) (l : V → V → ℝ) (b : ℝ) (t : ℕ) : Prop :=
  ∀ U : Set V, ∀ d : ℝ, 0 < d → ∃ c, Scatters G l U b t d c

/-- The nearest-terminal function, specified by attainment and the
lower bound against every terminal. -/
structure Nearest (G : SimpleGraph V) (l : V → V → ℝ) (K : Set V) (r : V → ℝ) : Prop where
  hit : ∀ x, ∃ a : K, distance G l x a = r x
  le : ∀ x (a : K), r x ≤ distance G l x a

section
variable [Fintype V] (gc : G.Connected) (hl : Lengths G l)

theorem exists_nearest (G : SimpleGraph V) (l : V → V → ℝ) (hk : K.Nonempty) :
    ∃ r, Nearest G l K r := by
  let _ : Nonempty K := hk.to_subtype
  have h (x : V) : ∃ a : K, ∀ z : K, distance G l x a ≤ distance G l x z := by
    obtain ⟨a, _, ha⟩ := exists_min_image (univ : Finset K) (fun a => distance G l x a)
      univ_nonempty
    exact ⟨a, fun z => ha z (mem_univ z)⟩
  choose f hf using h
  exact ⟨fun x => distance G l x (f x), fun x => ⟨f x, rfl⟩, hf⟩

include hl gc

theorem Nearest.nonneg (H : Nearest G l K r) (x : V) : 0 ≤ r x := by
  obtain ⟨a, ha⟩ := H.hit x
  exact (hl.dist_nonneg gc _ _).trans_eq ha

theorem Nearest.pos (H : Nearest G l K r) {x : V} (hx : x ∉ K) : 0 < r x := by
  obtain ⟨a, ha⟩ := H.hit x
  exact (hl.dist_pos gc (show x ≠ a from fun e => hx (e.symm ▸ a.property))).trans_eq ha

theorem Nearest.lip (H : Nearest G l K r) (x y : V) :
    r x ≤ distance G l x y + r y := by
  obtain ⟨a, ha⟩ := H.hit y
  exact (H.le x a).trans ((hl.triangle gc _ y _).trans_eq (by rw [ha]))

end

/-- Parameters shared by all graphs. The radius cutoff is `q*d`, and
`n` is the number of rounds of synchronous attachment at each scale.
The slack in these constants avoids normalizing the input lengths. -/
structure Parameters (b : ℝ) (t : ℕ) where
  q : ℝ
  n : ℕ
  beta : 1 ≤ b
  large : 8 * (b + 1) ≤ q
  rounds : (2 * (t : ℝ) + 1) * q + 2 * t + 1 ≤ n

namespace Parameters

/-- An Archimedean choice of the number of rounds works uniformly. -/
theorem feasible (hb : 1 ≤ b) (t : ℕ) : Nonempty (Parameters b t) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * (t : ℝ) + 1) * (8 * (b + 1)) + 2 * t + 1)
  exact ⟨⟨_, n, hb, le_rfl, hn⟩⟩

variable (P : Parameters b t)

theorem q_big : 16 ≤ P.q := by linarith only [P.beta, P.large]

theorem q_pos : 0 < P.q := by linarith only [P.q_big]

/-- Bound for the displacement of a label in units of its first scale. -/
def L : ℝ := 2 * P.n * (P.q + 1)

theorem L_nonneg : 0 ≤ P.L := by
  have := P.q_pos
  unfold L
  positivity

/-- Bound per edge near the scale of first assignment. -/
def E : ℝ := 8 * P.q * P.L + P.q

theorem E_nonneg : 0 ≤ P.E := by
  have := P.q_pos
  have := P.L_nonneg
  unfold E
  positivity

/-- A route entirely labeled at one stage. -/
def F : ℝ := 2 * t * P.E

theorem F_nonneg : 0 ≤ P.F := by
  have := P.E_nonneg
  unfold F
  positivity

/-- A route with unassigned gaps handled at the next scale. -/
def C : ℝ := P.F * P.q + t * (P.F * P.q + 2 * P.E)

theorem C_nonneg : 0 ≤ P.C := by
  have := P.q_pos
  have := P.E_nonneg
  have := P.F_nonneg
  unfold C
  positivity

/-- Uniform terminal stretch after summing the maximal blocks. -/
def stretch : ℝ := 8 * P.q * (P.C + 4 * P.L) + 1 + P.L

theorem stretch_ge : 1 ≤ P.stretch := by
  have := P.q_pos
  have := P.C_nonneg
  have := P.L_nonneg
  unfold stretch
  linarith only [P.L_nonneg, show 0 ≤ 8 * P.q * (P.C + 4 * P.L) by positivity]

end Parameters

/-- Vertices outside `U` have permanent labels. A witness walk to the
named terminal stays among assigned vertices with the same label.
The provisional values of `f` on `U` have no significance. -/
structure Labeled (G : SimpleGraph V) (K U : Set V) (f : V → K) : Prop where
  fixed : ∀ a : K, (a : V) ∉ U ∧ f a = a
  path : ∀ x ∉ U, ∃ p : G.Walk x (f x), Inside {z | z ∉ U ∧ f z = f x} p

/-- Start-of-stage invariants. The first displacement estimate keeps
the geometric sum bounded. The second persists to the final quotient. -/
structure Ready (G : SimpleGraph V) (l : V → V → ℝ) (K : Set V) (r : V → ℝ)
    (P : Parameters b t) (d : ℝ) (U : Set V) (f : V → K) : Prop
    extends Labeled G K U f where
  far : ∀ x ∈ U, d ≤ r x
  scale : ∀ x ∉ U, distance G l x (f x) ≤ P.L * d / P.q
  radius : ∀ x ∉ U, distance G l x (f x) ≤ P.L * r x

#print axioms exists_nearest
#print axioms Nearest.nonneg
#print axioms Nearest.pos
#print axioms Nearest.lip
#print axioms Parameters.feasible
#print axioms Parameters.q_big
#print axioms Parameters.q_pos
#print axioms Parameters.L_nonneg
#print axioms Parameters.E_nonneg
#print axioms Parameters.F_nonneg
#print axioms Parameters.C_nonneg
#print axioms Parameters.stretch_ge

end GNRS.Steiner
