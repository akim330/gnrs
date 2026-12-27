import Proofs.Combinatorics.GNRSBendSurfaceTraces

/-!
# Horizontal and vertical parts of an annular route

Use the two strips of a bank with two marks for the closed
horizontal interval. This makes extending through unmarked cells
independent of the number of columns between successive chords.
-/
noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

namespace Surface

variable (A : Annulus G M q)

/-- Union of the cells in a specified region of the grid. -/
def tiles (o : Fin n) (P : ℕ → ℕ → Prop) : Set V :=
  {v | ∃ z r, P (clock o z) r ∧ v ∈ A.cell z r}

/-- A closed horizontal interval. -/
def lane (o x y : Fin n) (i : ℕ) : Set V :=
  {v | ∃ z, clock o x ≤ clock o z ∧ clock o z ≤ clock o y ∧ v ∈ A.cell z i}

/-- A column, stopping at the given row. -/
def shaft (x : Fin n) (i : ℕ) : Set V :=
  {v | ∃ s ≤ i, v ∈ A.cell x s}

theorem join {S T : Set V} (cs : (G.induce S).Connected) (ct : (G.induce T).Connected)
    (h : Touch G S T) : (G.induce (S ∪ T)).Connected := by
  obtain ⟨x,hx,y,hy,xy⟩ := h
  exact connected_induce_union cs.preconnected ct.preconnected hx hy xy

theorem overlap {S T : Set V} (cs : (G.induce S).Connected) (ct : (G.induce T).Connected)
    (hi : i ≤ 2*q) (a : A.cell x i ⊆ S) (b : A.cell x i ⊆ T) :
    (G.induce (S ∪ T)).Connected := by
  obtain ⟨⟨v,h⟩⟩ := (A.conn x hi).nonempty
  exact induce_union_connected cs.preconnected ct.preconnected ⟨v,a h,b h⟩

theorem lane_conn (xy : clock o x ≤ clock o y) (hi : i ≤ 2*q) :
    (G.induce (lane A o x y i)).Connected := by
  rcases xy.eq_or_lt with h|lt
  · have eq : lane A o x y i = A.cell x i := by
      ext v
      exact ⟨fun ⟨z,l,r,e⟩ => clock_injective o (le_antisymm (r.trans h.ge) l) ▸ e,
        fun e => ⟨x,le_rfl,h.le,e⟩⟩
    rw [eq]
    exact A.conn x hi
  let X : Bank o true 1 := ⟨fun j => if j = 0 then x else y,by
    intro a b ab hb
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    subst a b
    exact lt⟩
  have eq : lane A o x y i = A.strip X 0 i ∪ A.strip X 1 i := by
    ext v
    change (_ ↔ (∃ z, clock o x ≤ clock o z ∧ clock o z ≤ clock o y - 1 ∧ v ∈ A.cell z i) ∨
      (∃ z, clock o y ≤ clock o z ∧ clock o z ≤ clock o y ∧ v ∈ A.cell z i))
    constructor
    · rintro ⟨z,l,h,e⟩
      rcases h.eq_or_lt with u|u
      · exact .inr ⟨z,u.ge,h,e⟩
      exact .inl ⟨z,l,by omega,e⟩
    rintro (⟨z,l,h,e⟩|⟨z,l,h,e⟩)
    · exact ⟨z,l,by omega,e⟩
    exact ⟨z,lt.le.trans l,h,e⟩
  rw [eq]
  exact join (A.strip_conn X (by decide) hi) (A.strip_conn X (by decide) hi)
    (A.strip_horiz X (i:=0) (by decide) hi)

theorem shaft_conn (x : Fin n) (hi : i ≤ 2*q) :
    (G.induce (shaft A x i)).Connected := by
  induction i with
  | zero =>
    have eq : shaft A x 0 = A.cell x 0 := by
      ext v
      exact ⟨fun ⟨s,h,e⟩ => Nat.eq_zero_of_le_zero h ▸ e,fun e => ⟨0,le_rfl,e⟩⟩
    rw [eq]
    exact A.conn x hi
  | succ i ih =>
    have eq : shaft A x (i+1) = shaft A x i ∪ A.cell x (i+1) := by
      ext v
      constructor
      · rintro ⟨s,h,e⟩
        rcases h.eq_or_lt with rfl|lt
        · exact .inr e
        exact .inl ⟨s,by omega,e⟩
      rintro (⟨s,h,e⟩|e)
      · exact ⟨s,by omega,e⟩
      exact ⟨i+1,le_rfl,e⟩
    rw [eq]
    exact join (ih (by omega)) (A.conn x hi)
      ((A.vert x hi).mono (fun _ h => ⟨i,le_rfl,h⟩) (Set.Subset.refl _))

#print axioms tiles
#print axioms lane
#print axioms shaft
#print axioms join
#print axioms overlap
#print axioms lane_conn
#print axioms shaft_conn

end Surface
end GNRS.Bend
