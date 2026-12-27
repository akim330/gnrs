import Proofs.Combinatorics.GNRSWidthAvoidCombined
import Proofs.Combinatorics.GNRSWidthTarget

/-!
# Passing to arbitrary tree decompositions

The width statement allows empty bags and empty adhesions. Adjoin one
fixed true vertex to every bag and supply complete piece graphs. This
costs one unit of the bag bound. The host graph, distances and height
remain unchanged throughout, including for a singleton host.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open SimpleGraph Problem Assembly

universe u

variable {V : Type*} {G : SimpleGraph V} {n w : ℕ}

/-- The running-intersection property is immediate for the new vertex.
For every other vertex its old occurrences were unchanged. -/
def rootBags (T : Decomposition G n) (o : V) : Decomposition G n where
  bag i := insert o (T.bag i)
  parent := T.parent
  earlier := T.earlier
  running := by
    intro i j x lt hx hy
    rcases hx with rfl | hx
    · exact Set.mem_insert _ _
    rcases hy with rfl | hy
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (T.running lt hx hy)
  cover x := by
    obtain ⟨i,hi⟩ := T.cover x
    exact ⟨i, Set.mem_insert_of_mem _ hi⟩
  edge := by
    intro x y adj
    obtain ⟨i,hx,hy⟩ := T.edge adj
    exact ⟨i, Set.mem_insert_of_mem _ hx, Set.mem_insert_of_mem _ hy⟩

theorem rootPieces [Finite V] (T : Decomposition G n) (o : V)
    (small : ∀ i, (T.bag i).ncard ≤ w) :
    (∀ i, ((rootBags T o).bag i).ncard ≤ w+1) ∧ Nonempty (Pieces (rootBags T o) (w+1)) := by
  let T' := rootBags T o
  have size (i) : (T'.bag i).ncard ≤ w+1 :=
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (small i) _)
  refine ⟨size,⟨⟨fun _ => ⊤, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro x y adj
    obtain ⟨i,hx,hy⟩ := T'.edge adj
    exact ⟨i,hx,hy,(SimpleGraph.top_adj _ _).mpr
      (fun eq => adj.ne (congrArg Subtype.val eq))⟩
  · intro i ne
    exact ⟨o,(Decomposition.input_iff ne).mpr ⟨Set.mem_insert _ _, Set.mem_insert _ _⟩⟩
  · intro i
    have sub : T'.input i ⊆ T'.bag i := by
      unfold Decomposition.input
      split
      · exact Set.empty_subset _
      · exact Set.inter_subset_left
    exact (Set.ncard_le_ncard sub).trans (size i)
  · intro _ _ _ _ _ _ _ _ ne
    exact (SimpleGraph.top_adj _ _).mpr ne

/-- Uniform amplitude and slot count for the two schedules. Every
graph-dependent choice occurs after these constants have been fixed. -/
def Engines : Prop :=
  ∀ (k : ℕ) (a : ℝ), 0 < k → 0 < a → a ≤ 1/4 →
    ∃ (α : ℝ) (N : ℕ), 0 < α ∧ α ≤ 1 ∧ 0 < N ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (n : ℕ) (T : Decomposition G n)
        (l : V → V → ℝ) (h : V → ℝ) (P : Display T l h k a), Pieces T k →
        P.PairEngine α N (4 * k.choose 2) ∧ P.SeparatorEngine α N

/-- Apply both schedules on the augmented decomposition. This is
conditional only on the two finite sampling constructions. -/
theorem Engines.width (schedules : Engines.{u}) : Extend.WidthTheorem.{u} := by
  intro w a ha small
  obtain ⟨α,N,pos,low,hn,run⟩ := schedules (w+1) a (Nat.succ_pos _) ha small
  obtain ⟨c,hc,law⟩ := Display.combined.{u} (w+1) a α N (Nat.succ_pos _) pos low hn
  refine ⟨c,upper (w+1),hc,upper_pos _,?_⟩
  intro V _ G gc n T size
  obtain ⟨o⟩ := gc.nonempty
  obtain ⟨bound,⟨W⟩⟩ := rootPieces T o size
  refine ⟨gc,?_⟩
  intro l hl h lip
  obtain ⟨P⟩ := display gc hl lip ha small bound
  obtain ⟨pair,sep⟩ := run V G n _ l h P W
  exact law V G n _ l h P W pair sep

#print axioms rootBags
#print axioms rootPieces
#print axioms Engines
#print axioms Engines.width

end GNRS.Width
