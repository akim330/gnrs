module

public import Proofs.Combinatorics.GNRSFlatBranches
public import Proofs.Combinatorics.GNRSFlatTrack
public import Proofs.Combinatorics.GNRSFlatTrim
public import Mathlib.Data.Fin.Rev

/-!
# The cylinder in the disk

Read the columns forwards or backwards according to the order of
their selected ports. A simultaneous reversal in every ring preserves
the grid edges and the closing edges. Every new branch contains the
trimmed cell on its own chosen original column.
-/

@[expose] public section

namespace GNRS.Flat.Spokes
open SimpleGraph Disc Grid Set

variable {V : Type*} {G : SimpleGraph V} {w h m n x y : ℕ}
  {M : Mesh G w h} {D : Set V} {g : Fin m → V} (A : Spokes M D g x y n)

/-- A cylindrical grid, with the column labels of its anchor cells. -/
theorem cylinder :
    ∃ (N : Model G n) (σ : Fin n → Fin n), Function.Injective σ ∧ Cylinder D g N ∧
      ∀ i j, M.cell (A.col (σ j)) (A.t i) ⊆ N.branch (i,j) := by
  have orient : ∃ σ : Fin n → Fin n, (σ = id ∨ σ = Fin.rev) ∧ StrictMono (A.port ∘ σ) := by
    rcases A.order with inc | dec
    · exact ⟨id,.inl rfl,inc⟩
    exact ⟨Fin.rev,.inr rfl,fun _ _ h => dec (Fin.rev_lt_rev.mpr h)⟩
  obtain ⟨σ,shape,sorted⟩ := orient
  have inj : Function.Injective σ := Function.Injective.of_comp sorted.injective
  let B (z : Fin n × Fin n) := A.branch z.1 (σ z.2)
  have across (i j k : Fin n) (eq : j.val+1 = k.val) : Touch G (B (i,j)) (B (i,k)) := by
    apply Touch.mono _ (A.sub _ _) (A.sub _ _)
    rcases shape with f | f
    · rw [f]
      exact A.across i j k eq
    rw [f]
    exact (A.across i k.rev j.rev (by simp only [Fin.val_rev]; omega)).symm
  have down (i k j : Fin n) (eq : i.val+1 = k.val) : Touch G (B (i,j)) (B (k,j)) :=
    (A.down i k (σ j) eq).mono (A.sub _ _) (A.sub _ _)
  have dis (z u) (ne : z ≠ u) : Disjoint (B z) (B u) := by
    apply A.branch_dis
    by_contra! eq
    exact ne (Prod.ext eq.1 (inj eq.2))
  have edge (z u) (e : (square n).Adj z u) : Touch G (B z) (B u) := by
    obtain ⟨i,j⟩ := z
    obtain ⟨k,l⟩ := u
    simp only [square,boxProd_adj,pathGraph_adj] at e
    rcases e with ⟨ik,rfl⟩ | ⟨jl,rfl⟩
    · exact ik.elim (down i k j) (fun h => (down k i j h).symm)
    exact jl.elim (across i j l) (fun h => (across i l j h).symm)
  let N : Model G n := ⟨B,fun _ => A.branch_conn _ _,dis,edge⟩
  refine ⟨N,σ,inj,⟨A.size,fun _ => A.branch_inside _ _,?_,?_,fun i j => A.deep i (σ j)⟩,?_⟩
  · intro i j k hj hk
    have zero : A.first.val = 0 := rfl
    have end' : A.last.val = n-1 := rfl
    change Touch G (B (i,k)) (B (i,j))
    apply Touch.mono _ (A.sub _ _) (A.sub _ _)
    rcases shape with f | f
    · rw [f,show k = A.last by omega,show j = A.first by omega]
      exact A.wrap i
    rw [f,show k.rev = A.first from Fin.ext (by rw [Fin.val_rev]; omega),
      show j.rev = A.last from Fin.ext (by rw [Fin.val_rev]; omega)]
    exact (A.wrap i).symm
  · refine ⟨_,sorted,?_⟩
    intro i hi j
    rw [show i = A.first from Fin.ext hi]
    exact A.leads_to _
  exact fun i j => (A.center _ _).trans (A.sub _ _)

/-- Transfer control over low-order separations from the original grid. -/
theorem tracked [Finite V] {s r R : ℕ} {X : Set V} {P : Model G s}
    {Q : Mesh G s s} (T : Spokes Q D g x y n) (sub : Q.Refines P)
    (old : P.Tracks X R) (room : r ≤ R) (size : r ≤ n) :
    ∃ N : Model G n, Cylinder D g N ∧ Flat.Tracks G N X r := by
  obtain ⟨N,σ,inj,c,cell⟩ := T.cylinder
  have cw (j) : T.col (σ j) < s := by have := T.cols T.first (σ j); omega
  let col (j) : Fin s := ⟨T.col (σ j),cw j⟩
  have distinct : Function.Injective col :=
    fun _ _ h => inj (T.inc.injective (congrArg Fin.val h))
  refine ⟨N,c,track P N old room size col distinct ?_⟩
  intro i j
  have th : T.t i < s := by have := T.rows i; omega
  obtain ⟨u,hu⟩ := Disc.inhabited (Q.conn (cw j) th)
  exact ⟨⟨T.t i,th⟩,u,cell _ _ hu,sub (col j) _ hu⟩

end GNRS.Flat.Spokes
