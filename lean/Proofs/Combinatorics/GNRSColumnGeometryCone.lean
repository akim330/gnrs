import Proofs.Combinatorics.GNRSRadialLaw

/-!
# Lifting forbidden minors through the inner ball

When the connected pieces outside a rooted ball all touch the ball,
their adjacency graph excludes K₄ and K₂,₃. This proves a version of
the obstruction in `geometry.tex`, lines 193–208, directly from the
two excluded minors. It applies to actual connected disjoint pieces
of the original graph. There is no claim that an arbitrary set of
individual column copies gives disjoint pieces.

We lift every connected induced branch using Mathlib's
`SimpleGraph.induceHomOfLE` and `SimpleGraph.Reachable.map`.
-/

namespace GNRS.Column
open SimpleGraph Problem Trace

variable {V I : Type*} {G : SimpleGraph V}

/-- Touching of two vertex sets by a graph edge. -/
def Touches (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

lemma Touches.symm {A B : Set V} (e : Touches G A B) : Touches G B A := by
  obtain ⟨x, hx, y, hy, h⟩ := e
  exact ⟨y, hy, x, hx, h.symm⟩

/-- Connected disjoint pieces, together with a single disjoint
connected apex adjacent to all of them. -/
structure Cone (G : SimpleGraph V) (I : Type*) where
  apex : Set V
  part : I → Set V
  inner : (G.induce apex).Connected
  outer : ∀ i, (G.induce (part i)).Connected
  separate : ∀ i, Disjoint apex (part i)
  apart : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  attach : ∀ i, Touches G apex (part i)

namespace Cone
variable (C : Cone G I)

/-- Contract the parts, discarding the apex for now. -/
def graph : SimpleGraph I where
  Adj i j := i ≠ j ∧ Touches G (C.part i) (C.part j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Expand a set of indices back to its set of original vertices. -/
def expand (S : Set I) : Set V := {x | ∃ i ∈ S, x ∈ C.part i}

lemma sub {S : Set I} {i : I} (hi : i ∈ S) : C.part i ⊆ C.expand S :=
  fun _ h => ⟨i, hi, h⟩

lemma inner_disjoint (S : Set I) : Disjoint C.apex (C.expand S) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨i, _, hi⟩
  exact Set.disjoint_left.mp (C.separate i) hx hi

lemma disjoint {S T : Set I} (h : Disjoint S T) :
    Disjoint (C.expand S) (C.expand T) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i, hi, hx⟩ ⟨j, hj, hy⟩
  have ne : i ≠ j := fun e => Set.disjoint_left.mp h (e ▸ hi) hj
  exact Set.disjoint_left.mp (C.apart i j ne) hx hy

lemma inner_touches {S : Set I} (h : (C.graph.induce S).Connected) :
    Touches G C.apex (C.expand S) := by
  obtain ⟨i, hi⟩ := h.nonempty
  obtain ⟨x, hx, y, hy, e⟩ := C.attach i
  exact ⟨x, hx, y, C.sub hi hy, e⟩

lemma touches {S T : Set I} (e : Touches C.graph S T) :
    Touches G (C.expand S) (C.expand T) := by
  obtain ⟨i, hi, j, hj, _, x, hx, y, hy, h⟩ := e
  exact ⟨x, C.sub hi hx, y, C.sub hj hy, h⟩

/-- A walk in the contracted graph can start and end at any chosen
representatives of its two endpoint pieces. -/
lemma reach {S : Set I} {i j : S} (p : (C.graph.induce S).Walk i j)
    (x y : C.expand S) (hx : x.val ∈ C.part i.val) (hy : y.val ∈ C.part j.val) :
    (G.induce (C.expand S)).Reachable x y := by
  induction p generalizing x with
  | @nil i =>
    exact (C.outer _ ⟨_, hx⟩ ⟨_, hy⟩).map (G.induceHomOfLE (C.sub i.property)).toHom
  | @cons i j k e q ih =>
    obtain ⟨u, hu, v, hv, huv⟩ := (show C.graph.Adj i.val j.val from e).2
    let a : C.expand S := ⟨u, C.sub i.property hu⟩
    let b : C.expand S := ⟨v, C.sub j.property hv⟩
    have hxa : (G.induce (C.expand S)).Reachable x a :=
      (C.outer i.val ⟨_, hx⟩ ⟨_, hu⟩).map (G.induceHomOfLE (C.sub i.property)).toHom
    have hab : (G.induce (C.expand S)).Adj a b := huv
    exact (hxa.trans hab.reachable).trans (ih b hv hy)

theorem connected {S : Set I} (h : (C.graph.induce S).Connected) :
    (G.induce (C.expand S)).Connected := by
  obtain ⟨i, hi⟩ := h.nonempty
  obtain ⟨x, hx⟩ := (C.outer i).nonempty
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, C.sub hi hx⟩, ?_⟩
  rintro ⟨y, j, hj, hy⟩
  obtain ⟨p⟩ := h ⟨i, hi⟩ ⟨j, hj⟩
  exact C.reach p _ _ hx hy

/-- A K₄ model in the quotient expands to four branches, and the
whole inner ball is a fifth branch meeting each of them. -/
theorem no_four (h : TwoExcluded G) : ¬ Minor (⊤ : SimpleGraph (Fin 4)) C.graph := by
  rintro ⟨B, conn, disj, hit⟩
  apply h.1
  let D : Fin 5 → Set V := Fin.cases C.apex (fun i => C.expand (B i))
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases
    · exact C.inner
    · exact C.connected (conn _)
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun e => (e rfl).elim
    · exact fun _ => C.inner_disjoint _
    · exact fun _ => (C.inner_disjoint _).symm
    · exact fun ne => C.disjoint (disj _ _ fun e => ne (congrArg Fin.succ e))
  · intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (e.ne rfl).elim
    · exact C.inner_touches (conn _)
    · exact (C.inner_touches (conn _)).symm
    · exact C.touches (hit _ _ ((top_adj _ _).mpr fun eq => e.ne (congrArg Fin.succ eq)))

/-- A K₂,₃ model expands similarly. Only the three branches on the
larger side need edges from the inner branch. -/
theorem no_two_three (h : TwoExcluded G) :
    ¬ Minor (completeBipartiteGraph (Fin 2) (Fin 3)) C.graph := by
  rintro ⟨B, conn, disj, hit⟩
  apply h.2
  let X : Fin 3 → Set V := Fin.cases C.apex (fun i => C.expand (B (.inl i)))
  let Y : Fin 3 → Set V := fun i => C.expand (B (.inr i))
  have side (i j : Fin 3) : Touches G (X i) (Y j) := by
    cases i using Fin.cases with
    | zero => exact C.inner_touches (conn (.inr j))
    | succ i => exact C.touches (hit (.inl i) (.inr j) (by simp))
  have cross (i j : Fin 3) : Disjoint (X i) (Y j) := by
    cases i using Fin.cases with
    | zero => exact C.inner_disjoint _
    | succ i => exact C.disjoint (disj (.inl i) (.inr j) (by simp))
  refine ⟨Sum.elim X Y, ?_, ?_, ?_⟩
  · rintro (i | j)
    · cases i using Fin.cases with
      | zero => exact C.inner
      | succ i => exact C.connected (conn (.inl i))
    · exact C.connected (conn (.inr j))
  · rintro (i | i) (j | j) ne
    · cases i using Fin.cases <;> cases j using Fin.cases
      · exact (ne rfl).elim
      · exact C.inner_disjoint _
      · exact (C.inner_disjoint _).symm
      · rename_i i j
        exact C.disjoint (disj (.inl i) (.inl j) fun e =>
          ne (congrArg Sum.inl (congrArg Fin.succ (Sum.inl.inj e))))
    · exact cross i j
    · exact (cross j i).symm
    · exact C.disjoint (disj (.inr i) (.inr j) fun e => ne (congrArg Sum.inr (Sum.inr.inj e)))
  · rintro (i | i) (j | j) e
    · simp at e
    · exact side i j
    · exact (side j i).symm
    · simp at e

#print axioms Touches.symm
#print axioms sub
#print axioms inner_disjoint
#print axioms disjoint
#print axioms inner_touches
#print axioms touches
#print axioms reach
#print axioms connected
#print axioms no_four
#print axioms no_two_three

end Cone
end GNRS.Column
