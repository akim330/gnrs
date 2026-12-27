import Proofs.Combinatorics.GNRSGridBramble
import Proofs.Combinatorics.GNRSGridControl
import Proofs.Combinatorics.GNRSGridMenger
import Proofs.Combinatorics.GNRSGridRoute
import Proofs.Combinatorics.GNRSGridSelection

/-!
# The grid minor theorem with control by a well-linked set

The thresholds depend only on the requested grid order. All hosts
are finite simple graphs and may be disconnected. The proof uses
vertex Menger to obtain linked paths through the majority bramble.
A critical array gives a grid via ordered contacts. In its absence
one can route the required passages simultaneously. Finally choose
the model inside a minimal spanning subgraph to obtain control.
-/

namespace GNRS.Grid
open SimpleGraph
universe u

/-- A sufficiently large family of pairwise linkable paths forces
a grid. This statement has no hypothesis on a prescribed set. -/
theorem linked_grid (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      LinkedPaths G a b → Nonempty (Model G n) := by
  obtain ⟨r,d,hr,hd,route⟩ := routing.{u} n hn
  obtain ⟨a,b,select⟩ := selection menger.{u} n r d hn hr hd
  refine ⟨a,b,?_⟩
  intro V _ G linked
  rcases select linked with ⟨H,le,array⟩ | model
  · obtain ⟨M⟩ := route array
    exact ⟨M.mono le⟩
  · exact model

/-- An arbitrary array, even one with repeated, unordered contacts,
has a linkage between each pair of rows using the columns. -/
theorem array_routing : Routing.{u} := by
  intro n hn
  obtain ⟨r,k,force⟩ := linked_grid.{u} n hn
  exact ⟨r,k,fun array => force array.linked⟩

/-- Forget the extra minimality and order information in the
selection step. Asking for a spare row guarantees that the full
linkage is nonempty, hence that there are enough columns. -/
theorem array_selection : Selection.{u} := by
  intro n r k hn
  obtain ⟨a,b,step⟩ := selection menger.{u} n (r+1) (k+1) hn (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨a,b,?_⟩
  intro V _ G link
  rcases step link with ⟨H,le,array⟩ | model
  · left
    obtain ⟨_,_,t,h,x,y,p,Q,I,J,path,dis,cols,apart,_,rows,wide,hit⟩ := array
    have upper := Finset.card_le_univ I
    rw [Fintype.card_fin] at upper
    have more : k+1 ≤ (k+1)*t := Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨f,hf⟩ := Route.select I (Nat.le_of_succ_le rows)
    obtain ⟨g,hg⟩ := Route.select J (Nat.le_of_succ_le (more.trans wide))
    refine ⟨fun i => {z | z ∈ (p (f i)).support},fun j => Q (g j),?_,
      fun j => (cols _).mono le,?_,fun i j ne => apart _ _ (g.injective.ne ne),?_⟩
    · intro i
      exact PathSet.mono ⟨x _,y _,p (f i),(path _).2.2,rfl⟩ le
    · exact fun i j ne => Set.disjoint_left.mpr fun z => dis _ _ (f.injective.ne ne) z
    · intro i j
      obtain ⟨z,hz,hq⟩ := hit _ (hf i) _ (hg j)
      exact ⟨z,hz,hq⟩
  · exact Or.inr model

/-- The ordinary grid theorem for every positive order. The
threshold is fixed before the graph, its size and the set `X`. -/
theorem uncontrolled : Uncontrolled.{u} := by
  intro n hn
  obtain ⟨a,b,force⟩ := linked_grid.{u} n hn
  obtain ⟨N,paths⟩ := extraction menger.{u} a b
  exact ⟨N,fun linked size => force (paths linked size)⟩

/-- The usual minor predicate of the GNRS problem. A zero by zero
grid is a minor even of the empty graph. -/
theorem grid_minor (n : ℕ) :
    ∃ k : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {X : Set V},
      WellLinked G X → k ≤ X.ncard → Problem.Minor (square n) G := by
  by_cases hn : 0 < n
  · obtain ⟨k,force⟩ := uncontrolled.{u} n hn
    refine ⟨k,?_⟩
    intro V _ G X linked size
    obtain ⟨M⟩ := force linked size
    exact M.minor
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    refine ⟨0,?_⟩
    intro V _ G X _ _
    let M : Model G 0 := ⟨fun _ => ∅,fun z => Fin.elim0 z.1,
      fun z => Fin.elim0 z.1,fun z => Fin.elim0 z.1⟩
    exact M.minor

/-- A prescribed side length is useful when the next construction
needs a specific number of rows or columns. Both parameters are
chosen before the threshold and the host. -/
theorem controlled_at_size (r n : ℕ) (hr : 0 < r) (large : 6*r ≤ n) :
    ∃ k : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {X : Set V},
      WellLinked G X → k ≤ X.ncard → ∃ M : Model G n, M.Tracks X r :=
  control_at uncontrolled r n hr large

/-- The controlled grid theorem. One model of side at least `r`
works for all the low-order separations with few points of `X`
on the first side, including points on the separator. -/
theorem controlled : Controlled.{u} :=
  control_of_uncontrolled uncontrolled

#print axioms linked_grid
#print axioms array_routing
#print axioms array_selection
#print axioms uncontrolled
#print axioms grid_minor
#print axioms controlled_at_size
#print axioms controlled
end GNRS.Grid
