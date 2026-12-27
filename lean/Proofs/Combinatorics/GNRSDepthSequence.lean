import Proofs.Combinatorics.GNRSDepthCuts

/-!
# The nested sequence for an ordered vortex

The gap between consecutive adhesion sets can be large. We retain
the entire sequence first, then take a torso carrying only the
boundary of each such region and its prescribed rim vertex.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


/-- A compatible sequence of minimum separations. Indices at
least `n` all give the same final separation. -/
structure Sequence (G : SimpleGraph V) (rim : Fin n → V) (k : ℕ) where
  left : ℕ → Set V
  right : ℕ → Set V
  optimal : ∀ t, Least G (prior rim t) (later rim t) (left t) (right t)
  small : ∀ t, (left t ∩ right t).ncard < k
  grow : Monotone left
  shrink : Antitone right
  start : left 0 = ∅
  full : left n = Set.univ

theorem Separable.sequence [Finite V] (h : Separable G rim k)
    (hn : 0 < n) (hk : 0 < k) : Nonempty (Sequence G rim k) := by
  choose L R opt using fun t => least G (prior rim t) (later rim t)
  have nested {t r : ℕ} (tr : t ≤ r) : L t ⊆ L r ∧ R r ⊆ R t :=
    (opt t).nested (opt r) (prefix_grows rim tr) (suffix_shrinks rim tr)
  refine ⟨L,R,opt,?_,fun _ _ tr => (nested tr).1,fun _ _ tr => (nested tr).2,?_,?_⟩
  · intro t
    obtain ⟨A,B,fits,small⟩ := h.all hn hk t
    exact ((opt t).order A B fits).trans_lt small
  · have left := (opt 0).order _ _ (endpoints rim hn)
    have eq := (opt 0).size _ _ (endpoints rim hn) (le_antisymm (by simp) left)
    exact (Set.eq_of_subset_of_ncard_le (Set.empty_subset _) eq).symm
  · have sub := (opt n).left
    rw [prior,ite_eq_left le_rfl] at sub
    exact Set.eq_univ_of_univ_subset sub

namespace Sequence
variable (U : Sequence G rim k) {i j b : Fin n} {x y : V}

/-- Adhesion at the cut immediately before index `t`. -/
def boundary (t : ℕ) := U.left t ∩ U.right t

/-- Unrestricted interval bag at one rim site. -/
def raw (i : Fin n) := U.left (i.val+1) ∩ U.right i.val

theorem left_rim (hi : i.val < t) : rim i ∈ U.left t := by
  apply (U.optimal t).left
  unfold prior
  split
  · exact Set.mem_univ _
  · exact ⟨i,hi,rfl⟩

theorem right_rim (hi : t ≤ i.val) : rim i ∈ U.right t := by
  apply (U.optimal t).right
  unfold later
  split
  · exact Set.mem_univ _
  · exact ⟨i,hi,rfl⟩

theorem site (i : Fin n) : rim i ∈ U.raw i :=
  ⟨U.left_rim (Nat.lt_succ_self _),U.right_rim le_rfl⟩

theorem interval (ib : i ≤ b) (bj : b ≤ j) (hi : x ∈ U.raw i) (hj : x ∈ U.raw j) :
    x ∈ U.raw b :=
  ⟨U.grow (Nat.succ_le_succ ib) hi.1, U.shrink bj hj.2⟩

theorem split (ij : i < j) (hi : x ∈ U.raw i) (hj : x ∈ U.raw j) :
    x ∈ U.boundary (i.val+1) := ⟨hi.1, U.shrink (show i.val+1 ≤ j.val from ij) hj.2⟩

theorem adhesion [Finite V] (ij : i < j) : (U.raw i ∩ U.raw j).ncard < k :=
  (Set.ncard_le_ncard (fun x (hx : x ∈ U.raw i ∩ U.raw j) => U.split ij hx.1 hx.2)).trans_lt (U.small _)

#print axioms Sequence
#print axioms Separable.sequence
#print axioms boundary
#print axioms raw
#print axioms left_rim
#print axioms right_rim
#print axioms site
#print axioms interval
#print axioms split
#print axioms adhesion

end Sequence
end GNRS.Depth
