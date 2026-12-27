import Mathlib.Tactic.Linarith

/-!
# One number that falls in every surgery

A cell carries a bound g on its thick surface patterns, a bound u on
its nested crosses, and a bound k on the jumps of a leap. When g falls,
the two later bounds may return to their largest values Q and K. When
u falls, k may return to K. A split can produce two such cells. The
number below exceeds the total afterwards in each of the three cases.
-/

namespace GNRS.Tiles

/-- The weight of a triple. A cell with u ≤ 1 has no cross and needs
no surgery. Cells with g = 0 or k = 0 do not occur. -/
def weight (Q K : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | _+1,0,_ => 0
  | _+1,1,_ => 0
  | _+1,_+2,0 => 0
  | g+1,u+2,k+1 =>
      1 + weight Q K g Q K + 2*weight Q K (g+1) (u+1) K + 2*weight Q K (g+1) (u+2) k
termination_by g u k => (g,u,k)

variable {Q K g u k : ℕ}

/-- Recording a handle or crosscap. -/
theorem weight_one (hu : 1 ≤ u) :
    weight Q K g Q K < weight Q K (g+1) (u+1) (k+1) := by
  obtain ⟨u,rfl⟩ : ∃ v, u = v+1 := ⟨u-1,by omega⟩
  rw [weight.eq_5]
  omega

/-- Two children with fewer nested crosses. -/
theorem weight_nested (hu : 1 ≤ u) :
    2*weight Q K (g+1) u K < weight Q K (g+1) (u+1) (k+1) := by
  obtain ⟨u,rfl⟩ : ∃ v, u = v+1 := ⟨u-1,by omega⟩
  rw [weight.eq_5 (g := g) (u := u) (k := k)]
  omega

/-- Two children with shorter leaps. -/
theorem weight_leap (hu : 1 ≤ u) :
    2*weight Q K (g+1) (u+1) k < weight Q K (g+1) (u+1) (k+1) := by
  obtain ⟨u,rfl⟩ : ∃ v, u = v+1 := ⟨u-1,by omega⟩
  change 2*weight Q K (g+1) (u+2) k < weight Q K (g+1) (u+2) (k+1)
  rw [weight.eq_5 (g := g) (u := u) (k := k)]
  omega

#print axioms weight
#print axioms weight_one
#print axioms weight_nested
#print axioms weight_leap

end GNRS.Tiles
