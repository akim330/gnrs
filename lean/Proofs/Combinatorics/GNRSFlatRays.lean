module

public import Proofs.Combinatorics.GNRSFlatSpokes
public import Proofs.Combinatorics.GNRSFlatInterior

/-!
# Reaching ordered ports from a screened square

The level-seven row is outside the extracted disk. From every
column of the central square the vertical segment to that row
is still present after the exceptional vertices are removed.
-/

@[expose] public section

namespace GNRS.Flat.Layout
open SimpleGraph Set

variable {V : Type*} [Finite V] {G : SimpleGraph V} {w h p n N : ℕ}

theorem rays (L : Layout w h p (side n) N) (M : Mesh G w h)
    (size : 4 ≤ n) (large : count p ≤ N) (avoid : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ (Z D : Set V) (m : ℕ) (g : Fin m → V) (x y : ℕ),
      Z.ncard ≤ exceptions p ∧ Disk G Z D g G ∧ Nonempty (Spokes M D g x y n) := by
  obtain ⟨Z,D,i,m,g,small,disk,clean,safe,out⟩ := L.interior M large avoid
  have h7 : 7 ≤ 8 := by decide
  have h6 : 6 ≤ 8 := by decide
  have h0 : 0 ≤ 8 := Nat.zero_le _
  have := L.nested (Nat.zero_le 7) h7 i
  have := L.rows h0
  have := L.cols h0 i
  have := L.base_w i
  have := L.base_h
  have := L.size i
  have := L.rows h6
  have := L.cols h6 i
  have ty : L.top 7 < L.top 6 :=
    (L.inner i le_rfl (L.cols h6 i).1 le_rfl (L.rows h6).2.1).2.2.1
  refine ⟨Z,D,m,g,L.left 0 i,L.top 0,small,disk,
    spokes disk size (by omega) (by omega)
      ((M.rect_mono le_rfl (L.base_w i) le_rfl L.base_h).trans safe)
      (t := L.top 7) (by omega) ?_ ?_⟩
  · intro c lc cr
    apply Disjoint.mono_left _ out.symm
    intro v hv
    apply ring_outer clean
    refine ⟨M.sub_rect (by omega) (by omega) le_rfl (by omega) hv,?_⟩
    intro prev
    have := L.locate M h6 prev (by omega) (by omega) hv
    omega
  intro c lc cr
  have sub : M.rect c c (L.top 7) (L.top 0) ⊆ (L.layers M).zone 7 i :=
    M.rect_mono (by omega) (by omega) le_rfl (by omega)
  exact clean.clear.mono_left (sub.trans ((L.layers M).mono h7 le_rfl i))

end GNRS.Flat.Layout
