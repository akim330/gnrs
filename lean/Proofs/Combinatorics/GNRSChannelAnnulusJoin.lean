import Proofs.Combinatorics.GNRSChannelAnnulusCentral

/-!
# Gluing two wings along a row of private bars

The top wing is read in decreasing depth and the bottom wing in
increasing depth. The two level-zero cells and their common bar form
one middle cell. Its two contacts in the mesh still come from the
two separate rim blocks.
-/

namespace GNRS.Strip.Wing
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {k w i j r s p : ℕ}
  {A B : Wing G S w k} {P : ℕ → List V}

def row (A B : Wing G S w k) (P : ℕ → List V) (i r : ℕ) :=
  if r < k then A.cell i (k-r) else if k < r then B.cell i (r-k) else A.joint B P i

theorem upper (hr : r < k) : A.row B P i r = A.cell i (k-r) := ite_eq_left hr

theorem lower (hr : k < r) : A.row B P i r = B.cell i (r-k) := by
  rw [row,ite_eq_right hr.not_gt,ite_eq_left hr]

theorem middle : A.row B P i k = A.joint B P i := by simp [row]

namespace Join

variable (J : Join A B R P)
include J

theorem separated (hi : i < w) (hr : r < 2*k+1)
    (hj : j < w) (hs : s < 2*k+1) (ne : i ≠ j ∨ r ≠ s) :
    Disjoint (A.row B P i r) (A.row B P j s) := by
  rcases lt_trichotomy r k with u | rfl | d
  · rw [upper u]
    rcases lt_trichotomy s k with v | rfl | e
    · rw [upper v]
      exact A.dis hi (by omega) hj (by omega) (by omega)
    · rw [middle]
      exact (A.off hi (by omega) (by omega)).symm.mono_right (J.middle_sub hj)
    rw [lower e]
    exact J.apart_cells hi hj (by omega) (by omega)
  · rw [middle]
    rcases lt_trichotomy s r with v | rfl | e
    · rw [upper v]
      exact (A.off hj (by omega) (by omega)).mono_left (J.middle_sub hi)
    · rw [middle]
      exact J.disjoint hi hj (by omega)
    rw [lower e]
    exact (B.off hj (by omega) (by omega)).mono_left (J.middle_sub hi)
  rw [lower d]
  rcases lt_trichotomy s k with v | rfl | e
  · rw [upper v]
    exact (J.apart_cells hj hi (by omega) (by omega)).symm
  · rw [middle]
    exact (B.off hi (by omega) (by omega)).symm.mono_right (J.middle_sub hj)
  rw [lower e]
  exact B.dis hi (by omega) hj (by omega) (by omega)

omit J in
theorem across (hi : i < w) (hr : r+1 < 2*k+1) :
    Touch G (A.row B P i r) (A.row B P i (r+1)) := by
  rcases lt_trichotomy r k with u | rfl | d
  · rw [upper u]
    rcases (show r+1 ≤ k from u).eq_or_lt with eq | lt
    · rw [eq,middle,show k-r = 1 by omega]
      exact (A.ver hi (y := 0) (by omega)).symm.mono Subset.rfl
        (fun _ h => .inl (.inl h))
    rw [upper lt,show k-r = k-(r+1)+1 by omega]
    exact (A.ver hi (by omega)).symm
  · rw [middle,lower (by omega),show r+1-r = 1 by omega]
    exact (B.ver hi (y := 0) (by omega)).mono (fun _ h => .inl (.inr h)) Subset.rfl
  rw [lower d,lower (by omega),show r+1-k = r-k+1 by omega]
  exact B.ver hi (by omega)

/-- A complete belt. Retaining P in the definition records the exact
bars rather than merely their vertex sets. -/
def belt (room : 6*p+3 ≤ k) : Belt G S p w (2*k+1) k where
  cell := A.row B P
  conn i r hi hr := by
    rcases lt_trichotomy r k with u | rfl | d
    · rw [upper u]
      exact A.conn hi (by omega)
    · rw [middle]
      exact J.middle_conn hi
    rw [lower d]
    exact B.conn hi (by omega)
  dis _ _ _ _ hi hr hj hs ne := J.separated hi hr hj hs ne
  hor i r hi hr := by
    rcases lt_trichotomy r k with u | rfl | d
    · rw [upper u,upper u]
      exact A.hor hi (by omega)
    · rw [middle,middle]
      exact (A.hor hi (Nat.succ_pos _)).mono
        (fun _ h => .inl (.inl h)) (fun _ h => .inl (.inl h))
    rw [lower d,lower d]
    exact B.hor hi (by omega)
  ver _ _ hi hr := across hi hr
  cover i r hi hr := by
    rcases lt_trichotomy r k with u | rfl | d
    · rw [upper u]
      exact A.cover hi (by omega)
    · rw [middle]
      exact J.middle_cover hi
    rw [lower d]
    exact B.cover hi (by omega)
  above := room
  below := by omega
  inside _ hi := by rw [middle]; exact J.middle_sub hi
  outside i r hi hr ne := by
    rcases lt_or_gt_of_ne ne with u | d
    · rw [upper u]
      exact A.off hi (by omega) (by omega)
    rw [lower d]
    exact B.off hi (by omega) (by omega)

/-- Record each upper and lower arc and the unmodified bar paths. -/
def marks (room : 6*p+3 ≤ k) : Marks (J.belt room) R where
  block s := if s then A.block else B.block
  pin s := if s then A.pin else B.pin
  bar := P
  point s i hi := by cases s; exact B.point hi; exact A.point hi
  nd s i hi := by cases s; exact B.nd hi; exact A.nd hi
  chain s i hi := by cases s; exact B.chain hi; exact A.chain hi
  pins _ hi := J.line hi
  dis i hi := by
    change Disjoint (nodes (A.block i)) (nodes (B.block i))
    rw [← A.first hi,← B.first hi]
    exact J.apart_cells hi hi (by omega) (by omega)
  cover i hi := by
    change A.row B P i k = nodes (A.block i) ∪ nodes (B.block i) ∪ nodes (P i)
    rw [middle,joint,pair,A.first hi,B.first hi]
  meet i hi := by
    change A.row B P i k ∩ R = nodes (A.block i) ∪ nodes (B.block i)
    rw [middle,J.middle_rim hi,pair,A.first hi,B.first hi]
  full x hx := by
    rw [J.rim] at hx
    rcases hx with h | h
    · obtain ⟨i,hi,h⟩ := A.rim_mem.mp h
      refine ⟨i,hi,show x ∈ A.row B P i k from ?_⟩
      rw [middle]
      exact .inl (.inl h)
    obtain ⟨i,hi,h⟩ := B.rim_mem.mp h
    refine ⟨i,hi,show x ∈ A.row B P i k from ?_⟩
    rw [middle]
    exact .inl (.inr h)
  trim _ hi := J.trim hi
  hor s i hi := by
    cases s
    · change Touch G (nodes (B.block i)) (nodes (B.block (i+1)))
      rw [← B.first (by omega),← B.first hi]
      exact B.hor hi (by omega)
    change Touch G (nodes (A.block i)) (nodes (A.block (i+1)))
    rw [← A.first (by omega),← A.first hi]
    exact A.hor hi (by omega)
  ver s i hi := by
    cases s
    · change Touch G (A.row B P i (k+1)) (nodes (B.block i))
      rw [lower (by omega),show k+1-k = 1 by omega,← B.first hi]
      exact (B.ver hi (y := 0) (by omega)).symm
    change Touch G (A.row B P i (k-1)) (nodes (A.block i))
    rw [upper (by omega),show k-(k-1) = 1 by omega,← A.first hi]
    exact (A.ver hi (y := 0) (by omega)).symm

#print axioms separated
#print axioms belt
#print axioms marks

end Join
end GNRS.Strip.Wing
