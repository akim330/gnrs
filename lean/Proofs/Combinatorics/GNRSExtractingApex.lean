import Proofs.Combinatorics.GNRSDepthFaithful
import Proofs.Combinatorics.GNRSDepthBiclique
import Proofs.Combinatorics.GNRSColumnGeometryPanel

/-!
# Deleting vertices of one cell of a system

A bounded set W of vertices of cell i, off the bare surface, is moved to
the exceptional set. The surface, the graph and all other cells stay as
they are. The union of the retained vertices and the exceptions is the
same as before, so no new residual component appears.

The conditions on a system mention a cell graph only between vertices of
its cell. So a cell graph may be replaced by another one which agrees
with it there.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth.Surface
open SimpleGraph Structure Function

variable {V : Type*} {G : SimpleGraph V} {S Z W : Set V} {q d : ℕ} {i : Fin q}
  {L : Fin q → List V} {A : Surface S (Set.range L) d}
  {cell : Fin q → Set V} {net net' : Fin q → SimpleGraph V}

/-- Only the edges inside each cell matter. -/
theorem System.agree (h : System G Z A cell net)
    (eq : ∀ j, ∀ x ∈ cell j, ∀ y ∈ cell j, (net j).Adj x y → (net' j).Adj x y) :
    System G Z A cell net' := by
  refine ⟨h.apart,h.meet,h.orders,fun x hx y hy e => ?_,h.holes⟩
  exact (h.edges x hx y hy e).imp id fun ⟨j,a,b,f⟩ => ⟨j,a,b,eq j x a y b f⟩

theorem Faithful.agree (h : Faithful G Z cell net)
    (eq : ∀ j, ∀ x ∈ cell j, ∀ y ∈ cell j, (net' j).Adj x y → (net j).Adj x y) :
    Faithful G Z cell net' :=
  fun j x hx y hy e => h j x hx y hy (eq j x hx y hy e)

/-- Every old vertex is still retained or has become exceptional. -/
theorem delete_cover (sub : W ⊆ cell i) :
    unionCells S (update cell i (cell i \ W)) ∪ (Z ∪ W) = unionCells S cell ∪ Z := by
  ext x
  constructor
  · rintro ((s | ⟨j,m⟩) | (z | w))
    · exact .inl (.inl s)
    · by_cases e : j = i
      · subst e
        rw [update_self] at m
        exact .inl (.inr ⟨j,m.1⟩)
      rw [update_of_ne e] at m
      exact .inl (.inr ⟨j,m⟩)
    · exact .inr z
    exact .inl (.inr ⟨i,sub w⟩)
  rintro ((s | ⟨j,m⟩) | z)
  · exact .inl (.inl s)
  · by_cases w : x ∈ W
    · exact .inr (.inr w)
    refine .inl (.inr ⟨j,?_⟩)
    by_cases e : j = i
    · subst e
      rw [update_self]
      exact ⟨m,w⟩
    rwa [update_of_ne e]
  exact .inr (.inl z)

theorem delete_sub (j : Fin q) : update cell i (cell i \ W) j ⊆ cell j := by
  by_cases e : j = i
  · subst e
    rw [update_self]
    exact Set.sdiff_subset
  rw [update_of_ne e]

/-- Delete vertices of one cell. All cell graphs are unchanged. -/
theorem System.delete [Finite V] (h : System G Z A cell net) (sub : W ⊆ cell i)
    (off : Disjoint S W) : System G (Z ∪ W) A (update cell i (cell i \ W)) net := by
  have small : unionCells S (update cell i (cell i \ W)) ⊆ unionCells S cell :=
    Set.union_subset_union Set.Subset.rfl fun _ ⟨j,m⟩ => ⟨j,delete_sub j m⟩
  have live {x : V} (hx : x ∈ unionCells S (update cell i (cell i \ W)) \ (Z ∪ W)) :
      x ∈ unionCells S cell \ Z := ⟨small hx.1,fun z => hx.2 (.inl z)⟩
  have keep {x : V} {j : Fin q} (hx : x ∉ Z ∪ W) (m : x ∈ cell j) :
      x ∈ update cell i (cell i \ W) j := by
    by_cases e : j = i
    · subst e
      rw [update_self]
      exact ⟨m,fun w => hx (.inr w)⟩
    rwa [update_of_ne e]
  refine ⟨fun j k ne => (h.apart j k ne).mono (delete_sub j) (delete_sub k),?_,h.orders,?_,?_⟩
  · intro j
    by_cases e : j = i
    · subst e
      rw [update_self,← h.meet j]
      ext x
      exact ⟨fun m => ⟨m.1,m.2.1⟩,fun m => ⟨m.1,m.2,Set.disjoint_left.mp off m.1⟩⟩
    rw [update_of_ne e]
    exact h.meet j
  · intro x hx y hy e
    exact (h.edges x (live hx) y (live hy) e).imp id fun ⟨j,a,b,f⟩ =>
      ⟨j,keep hx.2 a,keep hy.2 b,f⟩
  intro C f
  rw [delete_cover sub] at f
  obtain ⟨a,b,c⟩ := h.holes C f
  have le : Structure.rim G (unionCells S (update cell i (cell i \ W))) C \ (Z ∪ W) ⊆
      Structure.rim G (unionCells S cell) C \ Z :=
    fun x m => ⟨⟨small m.1.1,m.1.2⟩,fun z => m.2 (.inl z)⟩
  exact ⟨le.trans a,(Set.ncard_le_ncard le (Set.toFinite _)).trans b,c.subset le⟩

theorem Faithful.delete (h : Faithful G Z cell net) (sub : W ⊆ cell i)
    (apart : ∀ j, j ≠ i → Disjoint (cell j) (cell i)) :
    Faithful G (Z ∪ W) (update cell i (cell i \ W)) net := by
  intro j x hx y hy e
  obtain ⟨f,a,b⟩ := h j x (delete_sub j hx) y (delete_sub j hy) e
  have out {z : V} (m : z ∈ update cell i (cell i \ W) j) : z ∉ W := by
    by_cases eq : j = i
    · subst eq
      rw [update_self] at m
      exact m.2
    rw [update_of_ne eq] at m
    exact fun w => Set.disjoint_left.mp (apart j eq) m (sub w)
  exact ⟨f,not_or.mpr ⟨a,out hx⟩,not_or.mpr ⟨b,out hy⟩⟩

theorem supported_delete (h : Column.Supported G (unionCells S cell ∪ Z)) (sub : W ⊆ cell i) :
    Column.Supported G (unionCells S (update cell i (cell i \ W)) ∪ (Z ∪ W)) := by
  rwa [delete_cover sub]

#print axioms System.agree
#print axioms Faithful.agree
#print axioms delete_cover
#print axioms delete_sub
#print axioms System.delete
#print axioms Faithful.delete
#print axioms supported_delete

end GNRS.Depth.Surface
