import Proofs.Combinatorics.GNRSRoundCircuit

/-!
# Integer labels on both sides of a polygon

Choose the additive constant at a polygon vertex to be the
comparison of its two polygon incidences. Both receive value zero.
For each other incident edge the value is its local orientation.
Normalize the primitive to vanish on the polygon. It is now
constant on every component off the polygon, with exactly the
sign prescribed by every attachment.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Spin Set

variable {V : Type*} [Fintype V] {G H : SimpleGraph V}
  {x y z a b c d u v : V} {L M P Q : List V} {A B S T : Set V}


/-- The comparison at a vertex and the primitive are separated
so that an edge is read by either endpoint. -/
structure Indexing (D : Rotation G) (L : List V) where
  turn : V → V → ℤ
  height : V → ℤ
  level : ∀ ⦃x⦄, x ∈ L → height x = 0
  plain : ∀ ⦃x⦄, x ∉ L → ∀ y, turn x y = 0
  sign : ∀ ⦃x a b⦄, Next L a x → Next L x b →
    ∀ y, turn x y = side (D.rank x a) (D.rank x b) (D.rank x y)
  across : ∀ ⦃x y⦄, G.Adj x y → height x + turn x y = height y + turn y x

variable {D : Rotation G}

namespace Circuit

variable (C : Circuit G L)
include C

lemma comparison (D : Rotation G) :
    ∃ h : V → ℤ, (∀ x, x ∉ L → h x = 0) ∧ ∀ ⦃x a b⦄, Next L a x → Next L x b →
      h x = Spin.sign (D.rank x a) (D.rank x b) := by
  have ex (x : V) : ∃ v : ℤ, (x ∉ L → v = 0) ∧
      ∀ a b, Next L a x → Next L x b → v = Spin.sign (D.rank x a) (D.rank x b) := by
    by_cases hx : x ∈ L
    · obtain ⟨p,s,l,r⟩ := C.adjacent hx
      refine ⟨Spin.sign (D.rank x p) (D.rank x s),fun n => (n hx).elim,?_⟩
      intro a b u v
      rw [l.pred u C.nd,r.succ v C.nd]
    exact ⟨0,fun _ => rfl,fun _ _ u _ => (hx u.right).elim⟩
  choose h f g using ex
  exact ⟨h,f,fun _ _ _ => g _ _ _⟩

lemma indexable (D : Rotation G) : Nonempty (Indexing D L) := by
  classical
  let h := (C.comparison D).choose
  have low : ∀ x, x ∉ L → h x = 0 := (C.comparison D).choose_spec.1
  let t (x y : V) := h x + pair (D.rank x) (loop L x) (pulse y)
  have signs {x a b} (l : Next L a x) (r : Next L x b) (y : V) :
      t x y = side (D.rank x a) (D.rank x b) (D.rank x y) := by
    unfold t h side
    rw [(C.comparison D).choose_spec.2 l r,C.row l r,Spin.sub_left,pair_pulse,pair_pulse]
  obtain ⟨w,e⟩ := primitive D C.circulation h
  have along {x y} (n : Next L x y) : w x = w y := by
    obtain ⟨p,_,l,_⟩ := C.adjacent n.left
    obtain ⟨_,s,_,r⟩ := C.adjacent n.right
    have a : w y + t y x = w x + t x y := e (C.edge n)
    rw [signs n r,signs l n,same_left,same_right] at a
    omega
  obtain ⟨a,ha⟩ := Disc.inhabited C.connected
  refine ⟨⟨t,fun x => w x - w a,?_,?_,fun _ _ _ l r => signs l r,?_⟩⟩
  · intro x hx
    apply sub_eq_zero.mpr
    have chain := Depth.list_chain (R := fun u v => w u = w v)
      (fun _ _ m => .rel _ _ (along m)) hx ha
    clear hx ha
    induction chain with
    | rel _ _ h => exact h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  · intro x hx y
    simp [t,low _ hx,off hx,pair]
  intro x y xy
  have a : w y + t y x = w x + t x y := e xy
  omega

def labeling (C : Circuit G L) (D : Rotation G) : Indexing D L := (C.indexable D).some


#print axioms comparison
#print axioms indexable
#print axioms labeling

end Circuit
#print axioms Indexing
end GNRS.Round
