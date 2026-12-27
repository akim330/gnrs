import Proofs.Combinatorics.GNRSBendSurfaceMirror

/-!
# Prefix moves supplied by a handle

Taking the first a chords from one strand and the remaining
indices through k-1 from the other strand yields a cyclic
shift of k rows. Both a = 1 and a = k-1 are allowed, including
the degenerate rotation of a single row.
-/
noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

namespace Surface

/-- Place the first a rows of the prefix after its remaining rows. -/
def roll (k a i : ℕ) := if i < k then if i < a then k-a+i else i-a else i

theorem roll_rule (ha : a ≤ k) : Reorder k (roll k a) := by
  constructor
  · intro i hi
    unfold roll
    split_ifs <;> omega
  · intro i hi
    exact ite_eq_right (not_lt_of_ge hi)
  intro i j h
  unfold roll at h
  split_ifs at h <;> omega

theorem handle_jump (H : HandleAt N o p) (sub : N ⊆ M) (place : Within N o c d)
    (hk : 1 ≤ k) (kp : k ≤ p) (ak : a ≤ k) :
    Nonempty (Jump M o c d k (roll k a)) := by
  obtain ⟨A,B,xx,xy,yy⟩ := H
  let f (i : Fin k) : Fin p := ⟨i.val,i.isLt.trans_le kp⟩
  have fi : StrictMono f := fun _ _ h => h
  let X (i : Fin k) := if i.val < a then A.x (f i) else B.x (f i)
  let Y (i : Fin k) := if i.val < a then A.y (f i) else B.y (f i)
  refine build sub place hk (roll_rule ak) X Y ?_ ?_ ?_ ?_
  · intro i
    unfold X Y
    split
    · exact A.chord _
    exact B.chord _
  · intro i j
    unfold X Y
    split_ifs
    · exact xx.trans xy _ _
    · exact (xx.trans xy).trans yy _ _
    · exact xy _ _
    exact xy.trans yy _ _
  · intro i j h
    dsimp only [Function.comp_apply,X]
    split_ifs
    · exact A.first (fi h)
    · exact xx _ _
    · omega
    exact B.first (fi h)
  intro i j h
  unfold Y
  simp only [roll,i.isLt,j.isLt,↓reduceIte] at h
  split_ifs at h ⊢
  · exact A.last (fi (by omega))
  · exact yy _ _
  · omega
  exact B.last (fi (by omega))

theorem handle_moves (h : Handle N k) (sub : N ⊆ M) (place : Within N o c d)
    (wide : 2*p ≤ k) : Moves M o c d p := by
  have H := orient_handle o h wide
  constructor
  · intro r hr rp
    exact ⟨_,handle_jump H sub place hr rp (Nat.sub_le r 1),by unfold roll; split_ifs <;> omega⟩
  intro r hr rp
  exact ⟨_,handle_jump H sub place hr rp hr,by unfold roll; split_ifs <;> omega⟩

#print axioms roll
#print axioms roll_rule
#print axioms handle_jump
#print axioms handle_moves

end Surface
end GNRS.Bend
