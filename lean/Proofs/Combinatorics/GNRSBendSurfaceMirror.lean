import Proofs.Combinatorics.GNRSBendSurfaceRotate

/-!
# Legal moves from oriented patterns

Use the two actual endpoints of each selected chord. For the
crosscap, taking the first k chords reverses the k rimward rows.
For a handle choose an initial block of a chords from the first
strand and k-a from the second. The resulting permutation exchanges
the two blocks without changing the order within either one.
-/
noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

namespace Surface

/-- Injective reassignment of the prefix, fixing the remaining rows. -/
structure Reorder (k : ℕ) (σ : ℕ → ℕ) : Prop where
  low : ∀ i < k, σ i < k
  idle : ∀ i, k ≤ i → σ i = i
  inj : Function.Injective σ

/-- Extend the list by arbitrary unused entries. -/
def extendList (X : Fin k → Fin n) (o : Fin n) (i : ℕ) :=
  if h : i < k then X ⟨i,h⟩ else o

/-- Insert a finite reordering in an interval of the annulus. -/
theorem build (sub : N ⊆ M) (place : Within N o c d) (hk : 1 ≤ k)
    (R : Reorder k σ) (X Y : Fin k → Fin n)
    (chord : ∀ i, ({X i,Y i} : Chord n) ∈ N) (before : Before o X Y)
    (enter : StrictMono (clock o ∘ X))
    (leave : ∀ i j : Fin k, σ i.val < σ j.val → clock o (Y j) < clock o (Y i)) :
    Nonempty (Jump M o c d k σ) := by
  have left (i) := place (X i) ⟨_,chord i,by simp⟩
  have right (i) := place (Y i) ⟨_,chord i,by simp⟩
  have rm := left ⟨0,hk⟩
  refine ⟨⟨extendList X o,extendList Y o,rm.1.trans_le rm.2,?_,?_,?_,?_,?_,?_,
    R.low,R.idle,R.inj⟩⟩
  · intro i h
    rw [extendList,dite_eq_left h]
    exact (left _).1
  · intro i h
    rw [extendList,dite_eq_left h]
    exact (right _).2
  · intro i h j g
    rw [extendList,dite_eq_left h,extendList,dite_eq_left g]
    exact before _ _
  · intro i h
    rw [extendList,dite_eq_left h,extendList,dite_eq_left h]
    exact sub (chord _)
  · intro i h j g e
    rw [extendList,dite_eq_left h,extendList,dite_eq_left g]
    exact enter (show (⟨i,h⟩ : Fin k) < ⟨j,g⟩ from e)
  intro i h j g e
  rw [extendList,dite_eq_left g,extendList,dite_eq_left h]
  exact leave _ _ e

/-- Reverse a prefix. -/
def mirror (k i : ℕ) := if i < k then k-1-i else i

theorem mirror_rule (k : ℕ) : Reorder k (mirror k) := by
  constructor
  · intro i hi
    unfold mirror
    split <;> omega
  · intro i hi
    exact ite_eq_right (not_lt_of_ge hi)
  intro i j h
  unfold mirror at h
  split_ifs at h <;> omega

theorem crosscap_jump (A : Row N o p) (up : A.Up) (sub : N ⊆ M) (place : Within N o c d)
    (hk : 1 ≤ k) (kp : k ≤ p) : Nonempty (Jump M o c d k (mirror k)) := by
  let f (i : Fin k) : Fin p := ⟨i.val,i.isLt.trans_le kp⟩
  have fi : StrictMono f := fun _ _ h => h
  refine build sub place hk (mirror_rule _) (A.x ∘ f) (A.y ∘ f) (fun i => A.chord _)
    (fun i j => A.apart _ _) (A.first.comp fi) ?_
  intro i j h
  apply up
  apply fi
  unfold mirror at h
  split_ifs at h <;> omega

theorem crosscap_moves (h : Crosscap N k) (sub : N ⊆ M) (place : Within N o c d)
    (wide : 2*p ≤ k) : Moves M o c d p := by
  obtain ⟨A,up⟩ := orient_crosscap o h wide
  constructor
  · intro r hr rp
    exact ⟨_,crosscap_jump A up sub place hr rp,by unfold mirror; split <;> omega⟩
  intro r hr rp
  exact ⟨_,crosscap_jump A up sub place hr rp,by unfold mirror; split <;> omega⟩

#print axioms Reorder
#print axioms extendList
#print axioms build
#print axioms mirror
#print axioms mirror_rule
#print axioms crosscap_jump
#print axioms crosscap_moves

end Surface
end GNRS.Bend
