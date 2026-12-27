import Proofs.Combinatorics.GNRSDepthPatch

/-!
# Connecting a trimmed vortex

Add the next rim vertex to each bag except the last. Every old
occurrence interval either stays unchanged or gains its immediate
predecessor. Completing these enlarged bags makes all vertices of
the retained vortex reachable from the first site.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


namespace Torso
variable (U : Torso G rim k) {x y : V} {i j b : Fin n}


/-- The successor, fixing the final index. -/
def nextSite (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val+1,h⟩ else i

theorem next_eq (eq : i.val+1 = j.val) : nextSite i = j := by
  have lt : i.val+1 < n := eq.trans_lt j.isLt
  rw [nextSite,dite_eq_left lt]
  exact Fin.ext eq

theorem next_ge (i : Fin n) : i ≤ nextSite i := by
  unfold nextSite
  split
  · exact (Nat.le_succ _)
  · exact le_rfl

theorem next_le (lt : i < j) : nextSite i ≤ j := by
  unfold nextSite
  split
  · exact lt
  · exact lt.le

/-- Bags containing the consecutive rim pairs. -/
def expanded (i : Fin n) := insert (rim (nextSite i)) (U.bag i)

theorem original (i : Fin n) : U.bag i ⊆ U.expanded i := Set.subset_insert _ _

theorem expanded_small (i : Fin n) :
    (U.expanded i).ncard ≤ 2 * (k-1) + 2 :=
  (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (U.small i) 1)

theorem expanded_sub (i : Fin n) : U.expanded i ⊆ U.T := by
  rintro _ (rfl | hx)
  · exact U.retained _
  · exact U.sub i hx

theorem shift (hx : x ∈ U.expanded i) :
    ∃ j, i ≤ j ∧ j ≤ nextSite i ∧ x ∈ U.bag j := by
  rcases hx with rfl | hx
  · exact ⟨nextSite i,next_ge _,le_rfl,U.site _⟩
  exact ⟨i,le_rfl,next_ge _,hx⟩

theorem expanded_interval (ib : i ≤ b) (bj : b ≤ j)
    (hi : x ∈ U.expanded i) (hj : x ∈ U.expanded j) : x ∈ U.expanded b := by
  rcases ib.eq_or_lt with rfl | lt
  · exact hi
  obtain ⟨u,_,ub,hu⟩ := U.shift hi
  obtain ⟨v,jv,_,hv⟩ := U.shift hj
  exact U.original b (U.interval (ub.trans (next_le lt)) (bj.trans jv) hu hv)

theorem expanded_adhesion [Finite V] (ij : i < j) :
    (U.expanded i ∩ U.expanded j).ncard < k+1 := by
  have sub : U.expanded i ∩ U.expanded j ⊆ insert (rim (nextSite i)) (U.bag i ∩ U.bag j) := by
    rintro x ⟨(e|hx),hy⟩
    · exact .inl e
    obtain ⟨u,ju,_,hu⟩ := U.shift hy
    exact .inr ⟨hx,U.interval ij.le ju hx hu⟩
  exact (Set.ncard_le_ncard sub).trans_lt ((Set.ncard_insert_le _ _).trans_lt
    (Nat.succ_lt_succ (U.adhesion ij)))

/-- Widened bags preserve the same torso and the same slot assignment.
Use the sharper `expanded_small` for their cardinality. -/
def connectedBags [Finite V] (hk : 0 < k) : Torso G rim (k+1) where
  T := U.T
  bag := U.expanded
  slot := U.slot
  sub := U.expanded_sub
  site i := U.original i (U.site i)
  small i := by
    have h := U.expanded_small i
    omega
  cover x hx := U.original _ (U.cover x hx)
  interval _ _ _ ib bj _ := U.expanded_interval ib bj
  adhesion _ _ := U.expanded_adhesion
  edge := by
    intro x y hx hy e
    obtain ⟨i,xi,yi⟩ := U.edge hx hy e
    exact ⟨i,U.original _ xi,U.original _ yi⟩
  same := U.same
  attach _ _ hx hy e := U.original _ (U.attach hx hy e)

#print axioms nextSite
#print axioms next_eq
#print axioms next_ge
#print axioms next_le
#print axioms expanded
#print axioms original
#print axioms expanded_small
#print axioms expanded_sub
#print axioms shift
#print axioms expanded_interval
#print axioms expanded_adhesion
#print axioms connectedBags

end Torso
end GNRS.Depth
