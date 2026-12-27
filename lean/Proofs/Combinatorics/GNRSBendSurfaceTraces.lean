import Proofs.Combinatorics.GNRSBendSurfaceTarget

/-!
# Disjointness of the prefix routes in grid coordinates

The two bends of a path lie in disjoint column ranges. In the
left range a branch moving toward the boundary is still to the
left of every later bend. On the right the analogous statement
uses the output row. Rows outside the prefix go straight through.
-/

noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

namespace Surface

namespace Jump
variable (J : Jump M o c d k σ)

/-- The cells in an incoming bend, with column h and row r. -/
def Inward (c x i h r : ℕ) :=
  c ≤ h ∧ h ≤ x ∧ r ≤ i ∧ (r = i ∨ h = x)

/-- The cells in the outgoing bend. -/
def Outward (y d i h r : ℕ) :=
  y ≤ h ∧ h ≤ d ∧ r ≤ i ∧ (r = i ∨ h = y)

/-- Ordinary rows do not bend. -/
def Straight (c d i h r : ℕ) := c ≤ h ∧ h ≤ d ∧ r = i

/-- The trace in clockwise coordinates of the path entering on i. -/
def Uses (i h r : ℕ) : Prop :=
  (i < k ∧ (Inward (clock o c) (clock o (J.x i)) i h r ∨
    Outward (clock o (J.y i)) (clock o d) (σ i) h r)) ∨
  (k ≤ i ∧ Straight (clock o c) (clock o d) i h r)

theorem start (i : ℕ) : J.Uses i (clock o c) i := by
  rcases lt_or_ge i k with m|m
  · exact .inl ⟨m,.inl ⟨le_rfl,(J.first i m).le,le_rfl,.inl rfl⟩⟩
  exact .inr ⟨m,le_rfl,J.room.le,rfl⟩

theorem finish (i : ℕ) : J.Uses i (clock o d) (σ i) := by
  rcases lt_or_ge i k with m|m
  · exact .inl ⟨m,.inr ⟨J.last i m,le_rfl,le_rfl,.inl rfl⟩⟩
  exact .inr ⟨m,J.room.le,le_rfl,J.idle i m⟩

theorem span {h : ℕ} (e : J.Uses i h r) :
    clock o c ≤ h ∧ h ≤ clock o d ∧ (h = clock o c → r = i) := by
  rcases e with ⟨m,g⟩|⟨_,g⟩
  · have := J.first i m
    have := J.last i m
    have := J.apart i m i m
    unfold Inward Outward at g
    omega
  exact ⟨g.1,g.2.1,fun _ => g.2.2⟩

theorem shallow {h : ℕ} (e : J.Uses i h r) (hi : i < k) : r < k := by
  have := J.low i hi
  unfold Uses Inward Outward at e
  omega

theorem below {h : ℕ} (e : J.Uses i h r) (hi : i < p) (le : k ≤ p) : r < p := by
  rcases lt_or_ge i k with m|m
  · exact (J.shallow e m).trans_le le
  have eq := (e.resolve_left (fun z => (not_lt_of_ge m) z.1)).2.2.2
  exact eq ▸ hi

theorem unique_small {h : ℕ} (u : J.Uses i h r) (v : J.Uses j h r)
    (hi : i < k) (hj : j < k) : i = j := by
  have a := J.apart i hi j hj
  have b := J.apart j hj i hi
  rcases u.resolve_right (fun m => hi.not_ge m.1) with ⟨_,u|u⟩ <;>
    rcases v.resolve_right (fun m => hj.not_ge m.1) with ⟨_,v|v⟩
  · unfold Inward at u v
    rcases lt_trichotomy i j with h|h|h
    · have := J.enter i hi j hj h
      omega
    · exact h
    have := J.enter j hj i hi h
    omega
  · exact (a.not_ge (v.1.trans u.2.1)).elim
  · exact (b.not_ge (u.1.trans v.2.1)).elim
  apply J.inj
  unfold Outward at u v
  rcases lt_trichotomy (σ i) (σ j) with h|h|h
  · have := J.leave i hi j hj h
    omega
  · exact h
  have := J.leave j hj i hi h
  omega

theorem unique {h : ℕ} (u : J.Uses i h r) (v : J.Uses j h r) : i = j := by
  rcases lt_or_ge i k with hi|hi <;> rcases lt_or_ge j k with hj|hj
  · exact J.unique_small u v hi hj
  · have := J.shallow u hi
    unfold Uses Straight at v
    omega
  · have := J.shallow v hj
    unfold Uses Straight at u
    omega
  unfold Uses Straight at u v
  omega

include J in
theorem bounded (i : ℕ) (hi : i < p) (le : k ≤ p) : σ i < p :=
  J.below (J.finish i) hi le

#print axioms Inward
#print axioms Outward
#print axioms Straight
#print axioms Uses
#print axioms start
#print axioms finish
#print axioms span
#print axioms shallow
#print axioms below
#print axioms unique_small
#print axioms unique
#print axioms bounded

end Jump
end Surface
end GNRS.Bend
