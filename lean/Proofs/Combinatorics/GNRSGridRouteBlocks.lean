import Proofs.Combinatorics.GNRSGridRouteBand

/-!
# Consecutive blocks of a path or chain of connected sets

Use half-open intervals of indices. This operation is used twice in
routing, first to divide a path into row segments and then to collect
the row segments belonging to one grid column, including the gaps
between the columns selected by the pigeonhole argument.
-/

noncomputable section
namespace GNRS.Grid.Route
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {n d : ℕ}

/-- A chain need only be covered from the first cut to the last.
Surplus vertices at either end may be dropped. -/
structure Blocks (n d : ℕ) where
  cut : ℕ → ℕ
  inc : ∀ i, i < n → cut i < cut (i + 1)
  bound : cut n ≤ d

namespace Blocks

variable (L : Blocks n d)

lemma mono {a b : ℕ} (ab : a ≤ b) (bn : b ≤ n) : L.cut a ≤ L.cut b := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (L.inc b (by omega)).le

/-- The index belongs to the specified half-open block. -/
def has (i : Fin n) (a : Fin d) :=
  L.cut i.val ≤ a.val ∧ a.val < L.cut (i.val + 1)

lemma before {i j : Fin n} {a b : Fin d} (ij : i < j) (ha : L.has i a) (hb : L.has j b) :
    a < b :=
  Nat.lt_of_lt_of_le ha.2 ((L.mono ij j.isLt.le).trans hb.1)

lemma unique {i j : Fin n} {a : Fin d} (hi : L.has i a) (hj : L.has j a) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (lt_irrefl _ (L.before lt hi hj)).elim
  · exact eq
  · exact (lt_irrefl _ (L.before gt hj hi)).elim

/-- Collect every component of a chain in a specified block. -/
def part (R : Fin d → Set V) (i : Fin n) := {x | ∃ a, L.has i a ∧ x ∈ R a}

lemma sub (R : Fin d → Set V) {i : Fin n} {a : Fin d} (ha : L.has i a) :
    R a ⊆ L.part R i := fun _ h => ⟨a,ha,h⟩

/-- Glue successive members of the chain along actual graph edges. -/
private lemma interval (R : Fin d → Set V) (con : ∀ a, (G.induce (R a)).Connected)
    (step : ∀ a b : Fin d, a.val + 1 = b.val → Touch G (R a) (R b))
    (l u : ℕ) (h : l < u) (hd : u ≤ d) :
    (G.induce {x | ∃ a : Fin d, (l ≤ a.val ∧ a.val < u) ∧ x ∈ R a}).Connected := by
  induction u, h using Nat.le_induction with
  | base =>
    refine (congrArg (fun U => (G.induce U).Connected) ?_).mpr (con ⟨l,by omega⟩)
    ext x
    constructor
    · rintro ⟨a,⟨al,au⟩,hx⟩
      have e : a = ⟨l,by omega⟩ := Fin.ext (by simp; omega)
      rwa [← e]
    · exact fun hx => ⟨⟨l,by omega⟩,⟨le_rfl,lt_add_one _⟩,hx⟩
  | succ u hu ih =>
    let a : Fin d := ⟨u-1,by omega⟩
    let b : Fin d := ⟨u,hd⟩
    obtain ⟨x,hx,y,hy,e⟩ := step a b (by simp [a,b]; omega)
    have c := connected_induce_union (ih (by omega)).preconnected (con b).preconnected
      (show x ∈ {v | ∃ j : Fin d, (l ≤ j.val ∧ j.val < u) ∧ v ∈ R j}
        from ⟨a, by simp [a]; omega, hx⟩) hy e
    refine (congrArg (fun U => (G.induce U).Connected) ?_).mpr c
    ext z
    constructor
    · rintro ⟨j,⟨jl,ju⟩,hz⟩
      by_cases q : j.val < u
      · exact .inl ⟨j,⟨jl,q⟩,hz⟩
      · have e' : j = b := Fin.ext (by simp [b]; omega)
        exact .inr (e' ▸ hz)
    · rintro (⟨j,⟨jl,ju⟩,hz⟩ | hz)
      · exact ⟨j,⟨jl,by omega⟩,hz⟩
      · exact ⟨b,by simp [b]; omega,hz⟩

theorem connected (R : Fin d → Set V) (con : ∀ a, (G.induce (R a)).Connected)
    (step : ∀ a b : Fin d, a.val + 1 = b.val → Touch G (R a) (R b))
    (i : Fin n) : (G.induce (L.part R i)).Connected :=
  interval R con step _ _ (L.inc i i.isLt) ((L.mono i.isLt le_rfl).trans L.bound)

/-- The last member of one block and the first of the next still
witness the edge between the two unions. -/
theorem touch (R : Fin d → Set V)
    (step : ∀ a b : Fin d, a.val + 1 = b.val → Touch G (R a) (R b))
    (i j : Fin n) (ij : i.val + 1 = j.val) : Touch G (L.part R i) (L.part R j) := by
  have left := L.inc i i.isLt
  rw [ij] at left
  have right := L.inc j j.isLt
  have bound := (L.mono j.isLt le_rfl).trans L.bound
  change L.cut (j.val + 1) ≤ d at bound
  let a : Fin d := ⟨L.cut j.val - 1,by omega⟩
  let b : Fin d := ⟨L.cut j.val,by omega⟩
  apply (step a b (by dsimp [a,b]; omega)).mono
  · exact L.sub _ (by unfold has; rw [ij]; dsimp [a]; omega)
  · exact L.sub _ ⟨le_rfl,right⟩

#print axioms Blocks
#print axioms mono
#print axioms has
#print axioms before
#print axioms unique
#print axioms part
#print axioms sub
#print axioms interval
#print axioms connected
#print axioms touch

end Blocks
end GNRS.Grid.Route
