import Proofs.Combinatorics.GNRSStripBelt

/-!
# Choosing one window with an intact collar

A deleted vertex can also damage an unmarked part of one prescribed
collar. Discard those windows in addition to the marked ones. Among
the survivors one cannot admit a crossing, since simultaneous such
crossings would give the excluded clique minor.
-/

noncomputable section
open scoped Classical
namespace GNRS.Strip
open SimpleGraph Flat Set

variable {V : Type*} {G H X : SimpleGraph V} {p w h n k m : ℕ}
    {S Z I J D : Set V} {M : Belt G S p w h k} {U : Blocks w n}
    {g : Fin m → V} {L : List V} {i : Fin n}

/-- The jump-screening theorem can remove at most twice the
packing threshold in vertices and ten times that in windows.
Two more thresholds account for prescribed private reserves. -/
def cost (p : ℕ) := 12*Mesh.jumpCost p+Bend.PairGrid.needed p

lemma undamaged (R : Fin n → Set V) (dis : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (Z : Finset V) : ∃ E : Finset (Fin n), E.card ≤ Z.card ∧
      ∀ i ∉ E, Disjoint (R i) (Z : Set V) := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl _ => exact ⟨∅,by simp,fun i => isEmptyElim i⟩
  | inr poss =>
    obtain ⟨fallback⟩ := poss
    have owner (v : V) : ∃ i, ∀ j, v ∈ R j → j = i := by
      by_cases hit : ∃ i, v ∈ R i
      · obtain ⟨a,ha⟩ := hit
        exact ⟨a,fun j h => by_contra (fun ne => Set.disjoint_left.mp (dis j a ne) h ha)⟩
      exact ⟨fallback,fun j h => (hit ⟨j,h⟩).elim⟩
    choose f h using owner
    refine ⟨Z.image f,Finset.card_image_le,?_⟩
    intro i out
    exact Set.disjoint_left.mpr fun v m hv =>
      out (Finset.mem_image.mpr ⟨v,hv,(h v i m).symm⟩)

namespace Belt

theorem find_of_sparse (M : Belt G S p w h k) (U : Blocks w n) (R : Fin n → Set V)
    (dis : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (wide : cost p ≤ n)
    (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G)
    (sparse : (M.layers U).Sparse G (Mesh.jumpCost p)) :
    ∃ (Z : Finset V) (i : Fin n), Z.card ≤ 2*Mesh.jumpCost p ∧
      Disjoint (R i) (Z : Set V) ∧ M.Quiet U Z i := by
  obtain ⟨Z,E,small,limit,survives⟩ := (M.layers U).screen sparse
  obtain ⟨F,card,fresh⟩ := undamaged R dis Z
  have enough : (E ∪ F).card+Bend.PairGrid.needed p ≤ n := by
    have := Finset.card_union_le E F
    unfold cost at wide
    omega
  obtain ⟨i,out,quiet⟩ := M.quiet U excluded (E ∪ F) enough
    (fun i h => survives i (fun t => h (Finset.mem_union_left _ t)))
  exact ⟨Z,i,small,fresh i (fun t => out (Finset.mem_union_right _ t)),quiet⟩

/-- The collar may use only the part of G in the local domain.
Its rerouted crossing would, via access, survive in the ambient G.
The input D can be any subdomain on which the two graphs agree. -/
theorem Quiet.clear [Finite V] [NeZero m] (q : M.Quiet U Z i)
    (sub : X ≤ G) (same : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → X.Adj x y)
    (c : Collar X H I J L.get g)
    (a : Access G J (available G S Z (M.layers U) i) g (M.banks.front true)
      (M.banks.front false) (U.left i - 2) (U.right i + 2)) :
    Disc.Clear G D L := by
  by_contra bad
  have bad' : ¬ Disc.Clear X D L := by
    intro good
    apply bad
    rintro u v s t order ⟨P,Q,p,r,pc,qc,d,e⟩
    exact good order ⟨P,Q,p,r,pc.mono (fun x y h => same _ (p x.2) _ (p y.2) h),
      qc.mono (fun x y h => same _ (r x.2) _ (r y.2) h),d,e⟩
  exact q.no (a.swap sub c.gates.distinct (root_cross c bad'))

end Belt

#print axioms cost
#print axioms undamaged
#print axioms Belt.find_of_sparse
#print axioms Belt.Quiet.clear
end GNRS.Strip
