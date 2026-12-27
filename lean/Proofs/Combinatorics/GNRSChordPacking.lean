import Proofs.Combinatorics.GNRSChordIntervals
import Proofs.Combinatorics.GNRSChordLocal
import Proofs.Combinatorics.GNRSChordOrder
import Proofs.Combinatorics.GNRSChordRemote

/-!
# From separated jumps to a clique minor

Treat a jump as a closed interval in rank space. Many disjoint
intervals give the blocks directly. Many intervals with a common
point put every lower site before every upper site, so the upper
sites can be paired away from all the lower ones. The same pairing
argument will apply when the undesignated sites are crowded.
-/

namespace GNRS.Chord
open SimpleGraph Bend Finset

variable {n h w q t N : ℕ} {V : Type*} {G : SimpleGraph V} {M : Family n}
  {o : Fin n} {f : Bool} (A : Annulus G M h) (R : Rungs M o f w)

include A

/-- Extract the ordered remote pairs from any collection of jumps
whose second ends all lie beyond the active first ends on the same
side in rank space. Only the first ends have to be mutually spaced. -/
theorem many_remote {α : Type*} (I : Finset α) (a b : α → Fin n)
    (hq : 0 < q) (many : remoteBound q ≤ I.card)
    (jump : ∀ i ∈ I, ({a i,b i} : Bend.Chord n) ∈ M)
    (free : ∀ i ∈ I, R.free (a i) ∧ R.free (b i))
    (margin : ∀ i ∈ I, 2 ≤ R.rank (a i) ∧ R.rank (a i) + 2 ≤ w)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 2 ≤ Nat.dist (R.rank (a i)) (R.rank (a j)))
    (inj : ∀ i ∈ I, ∀ j ∈ I, b i = b j → i = j)
    (apart : (∀ i ∈ I, ∀ j ∈ I, R.rank (a i) + 2 ≤ R.rank (b j)) ∨
      (∀ i ∈ I, ∀ j ∈ I, R.rank (b j) + 2 ≤ R.rank (a i)))
    (room : t+1 ≤ h) (wide : PairGrid.needed t ≤ q) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G := by
  have distinct (i) (hi : i ∈ I) (j) (hj : j ∈ I) (e : R.rank (a i) = R.rank (a j)) :
      i = j := by
    by_contra ne
    exact ranks_ne (sep i hi j hj ne) e
  obtain ⟨e,mem,up,remote,side⟩ := ordered I (R.rank ∘ a) (clock o ∘ b)
    (fun i => clock o (b i) < clock o R.cut) distinct
    (fun i hi j hj eq => inj i hi j hj (clock_injective o eq)) hq many
  refine ordered_remote A R (a ∘ e) (b ∘ e) hq (fun i => jump _ (mem i))
    (fun i => free _ (mem i)) (fun i => margin _ (mem i)) ?_ remote side ?_ room wide
  · intro i j ij
    have lt : R.rank (a (e i)) < R.rank (a (e j)) := up ij
    have ne : e i ≠ e j := fun eq => lt.ne (congrArg (R.rank ∘ a) eq)
    exact clearance lt.le (sep _ (mem i) _ (mem j) ne)
  · exact apart.imp (fun h i j => h _ (mem i) _ (mem j))
      (fun h i j => h _ (mem i) _ (mem j))

/-- Either use successive proper intervals or group a large
overlapping family by joining pairs of its upper ends. -/
theorem packed_clique (a b : Fin N → Fin n)
    (hq : 0 < q) (many : intervalBound q (remoteBound q) ≤ N)
    (jump : ∀ i, ({a i,b i} : Bend.Chord n) ∈ M)
    (free : ∀ i, R.free (a i) ∧ R.free (b i))
    (margin : ∀ i, 2 ≤ R.rank (a i) ∧ R.rank (b i) + 2 ≤ w)
    (pair : ∀ i, R.rank (a i) + 2 ≤ R.rank (b i))
    (left : ∀ i j, i ≠ j → 2 ≤ Nat.dist (R.rank (a i)) (R.rank (a j)))
    (right : ∀ i j, i ≠ j → 2 ≤ Nat.dist (R.rank (b i)) (R.rank (b j)))
    (cross : ∀ i j, 2 ≤ Nat.dist (R.rank (a i)) (R.rank (b j)))
    (room : t+1 ≤ h) (wide : PairGrid.needed t ≤ q) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G := by
  have proper (i) : R.rank (a i) < R.rank (b i) := by have := pair i; omega
  rcases intervals (R.rank ∘ a) (R.rank ∘ b) proper many hq (remoteBound_pos q) with
    ⟨e,order⟩ | ⟨I,large,overlap⟩
  · refine ordered_direct A R (a ∘ e) (b ∘ e) hq (fun i => jump (e i))
      (fun i => free (e i)) (fun i => margin (e i)) (fun i => pair (e i)) ?_ room wide
    intro i j ij
    exact clearance (order i j ij).le ((Nat.dist_comm _ _).trans_ge (cross (e j) (e i)))
  · refine many_remote A R I a b hq large (fun i _ => jump i) (fun i _ => free i) ?_
      (fun i _ j _ => left i j) ?_ (.inl ?_) room wide
    · intro i _
      exact ⟨(margin i).1, Nat.add_le_add_right (proper i).le 2 |>.trans (margin i).2⟩
    · intro i _ j _ e
      by_contra ne
      exact ranks_ne (right i j ne) (congrArg R.rank e)
    · exact fun i hi j hj => clearance (overlap i hi j hj) (cross i j)

/-- Orient each jump independently by increasing rank. Clearance
between different jumps is symmetric in their two ends, so this
keeps the entire collection and costs no factor in its size. -/
theorem spaced_clique (x y : Fin N → Fin n)
    (hq : 0 < q) (many : intervalBound q (remoteBound q) ≤ N)
    (jump : ∀ i, ({x i,y i} : Bend.Chord n) ∈ M)
    (free : ∀ i, R.free (x i) ∧ R.free (y i))
    (margin : ∀ i, 2 ≤ R.rank (x i) ∧ R.rank (x i) + 2 ≤ w ∧
      2 ≤ R.rank (y i) ∧ R.rank (y i) + 2 ≤ w)
    (left : ∀ i j, i ≠ j → 2 ≤ Nat.dist (R.rank (x i)) (R.rank (x j)))
    (right : ∀ i j, i ≠ j → 2 ≤ Nat.dist (R.rank (y i)) (R.rank (y j)))
    (cross : ∀ i j, 2 ≤ Nat.dist (R.rank (x i)) (R.rank (y j)))
    (room : t+1 ≤ h) (wide : PairGrid.needed t ≤ q) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G := by
  have orient (i) : ∃ u v, ({u,v} : Bend.Chord n) = {x i,y i} ∧
      R.rank u + 2 ≤ R.rank v := by
    rcases le_total (R.rank (x i)) (R.rank (y i)) with le | le
    · exact ⟨_,_,rfl,clearance le (cross i i)⟩
    · exact ⟨_,_,pair_comm _ _,clearance le ((Nat.dist_comm _ _).trans_ge (cross i i))⟩
  choose a b eq pair using orient
  have ma (i) : a i = x i ∨ a i = y i := by
    have h : a i ∈ ({x i,y i} : Bend.Chord n) := (eq i) ▸ mem_insert_self _ _
    simpa using h
  have mb (i) : b i = x i ∨ b i = y i := by
    have h : b i ∈ ({x i,y i} : Bend.Chord n) :=
      (eq i) ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa using h
  -- Any choice of one endpoint per distinct jump is separated.
  have sep {i j} (ne : i ≠ j) {u v} (hu : u = x i ∨ u = y i) (hv : v = x j ∨ v = y j) :
      2 ≤ Nat.dist (R.rank u) (R.rank v) := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact left i j ne
    · exact cross i j
    · exact (Nat.dist_comm _ _).trans_ge (cross j i)
    · exact right i j ne
  refine packed_clique A R a b hq many (fun i => (eq i).symm ▸ jump i) ?_ ?_ pair
    (fun i j ne => sep ne (ma i) (ma j)) (fun i j ne => sep ne (mb i) (mb j)) ?_ room wide
  · intro i
    exact ⟨(ma i).elim (fun h => h.symm ▸ (free i).1) (fun h => h.symm ▸ (free i).2),
      (mb i).elim (fun h => h.symm ▸ (free i).1) (fun h => h.symm ▸ (free i).2)⟩
  · intro i
    obtain ⟨lx,hx,ly,hy⟩ := margin i
    exact ⟨(ma i).elim (fun h => h.symm ▸ lx) (fun h => h.symm ▸ ly),
      (mb i).elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)⟩
  · intro i j
    by_cases same : i = j
    · subst j
      have := pair i
      unfold Nat.dist
      omega
    exact sep same (ma i) (mb j)

#print axioms many_remote
#print axioms packed_clique
#print axioms spaced_clique
end GNRS.Chord
