import Proofs.Combinatorics.GNRSTilesRetreatOne
import Proofs.Combinatorics.GNRSTilesPlaced

/-!
# Return one new ring to the cell

A surgery has replaced the cells in I by one new cell. The surface D
does not contain the new protected ring, and the surface B contains it.
Pass from B to D and put the ring back into the cell. It does not matter
how many annuli were cut to build the ring.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Depth.Surface.System Round Flat Steiner Function

universe u
variable {V : Type u} {G P N : SimpleGraph V} {L M : List V} {S T Z J Y : Set V}
  {q m t : ℕ} {I : Set (Fin q)} {f : Fin q → List V}
  {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}

/-- Change the entry of the only new index. -/
theorem update_revise {α : Type u} (p : Fin q → α) (x y : α) :
    update (revise I p (fun _ : Fin 1 => x)) (Retreat.placed I 0) y =
      revise I p (fun _ : Fin 1 => y) := by
  funext k
  obtain ⟨j | j,rfl⟩ := (index I 1).surjective k
  · rw [update_of_ne,System.old,System.old]
    exact fun h => Sum.inl_ne_inr ((index I 1).injective h)
  obtain rfl := Subsingleton.elim j 0
  rw [System.add]
  exact Function.update_self (β := fun _ => α) (Retreat.placed I 0) y _

/-- The retreat through one ring. I may contain several indices. -/
theorem retreat_one (D : Surface S (Set.range (revise I f (fun _ : Fin 1 => M))) m)
    (B : Surface T (Set.range (revise I f (fun _ : Fin 1 => L))) m)
    (area : T = S ∪ Y) (o : Perimeters (revise I f (fun _ : Fin 1 => M)))
    (ring : Ring P Y L M) (meet : S ∩ Y = nodes M)
    (edges : ∀ x y, B.Edge x y → D.Edge x y ∨ P.Adj x y) :
    Retreat D B (Retreat.incoming I 1) (Retreat.padded I (fun _ : Fin 1 => Y))
      (Retreat.padded I (fun _ : Fin 1 => P)) := by
  have all {k} (h : k ∈ Retreat.incoming I 1) : k = Retreat.placed I 0 := by
    obtain ⟨j,rfl⟩ := h
    rw [Subsingleton.elim j 0]
  have at_new {α : Type u} (p : Fin q → α) (x : α) :
      revise I p (fun _ : Fin 1 => x) (Retreat.placed I 0) = x := System.add _
  refine ⟨o,?_,fun k h => Retreat.previous h,?_,?_,?_,?_⟩
  · rw [area]
    congr 1
    ext v
    simp only [Set.mem_iUnion]
    constructor
    · exact fun h => ⟨_,Retreat.used 0,by rwa [Retreat.entry]⟩
    rintro ⟨k,h,m⟩
    obtain rfl := all h
    rwa [Retreat.entry] at m
  · intro k h
    obtain rfl := all h
    rwa [Retreat.entry,at_new]
  · exact fun k h l g ne => (ne ((all h).trans (all g).symm)).elim
  · intro k h
    obtain rfl := all h
    rwa [Retreat.entry,Retreat.entry,at_new,at_new]
  intro x y e
  exact (edges x y e).imp_right fun h => ⟨_,Retreat.used 0,by rwa [Retreat.entry]⟩

theorem return_one {D : Surface S (Set.range (revise I f (fun _ : Fin 1 => M))) m}
    {B : Surface T (Set.range (revise I f (fun _ : Fin 1 => L))) m}
    (area : T = S ∪ Y) (o : Perimeters (revise I f (fun _ : Fin 1 => M)))
    (ring : Ring P Y L M) (meet : S ∩ Y = nodes M)
    (edges : ∀ x y, B.Edge x y → D.Edge x y ∨ P.Adj x y)
    (sys : Surface.System G Z B (revise I cell (fun _ : Fin 1 => J))
      (revise I net (fun _ : Fin 1 => N)))
    (ok : Faithful G Z (revise I cell (fun _ : Fin 1 => J)) (revise I net (fun _ : Fin 1 => N)))
    (sup : Supported G (unionCells T (revise I cell (fun _ : Fin 1 => J)) ∪ Z))
    (clean : Disjoint Y Z) (real : P ≤ G) :
    Surface.System G Z D (revise I cell (fun _ : Fin 1 => J ∪ Y))
      (revise I net (fun _ : Fin 1 => internal N J ⊔ P)) ∧
    Faithful G Z (revise I cell (fun _ : Fin 1 => J ∪ Y))
      (revise I net (fun _ : Fin 1 => internal N J ⊔ P)) ∧
    Supported G (unionCells S (revise I cell (fun _ : Fin 1 => J ∪ Y)) ∪ Z) ∧
    J ∩ Y = nodes L := by
  subst area
  have at_new {α : Type u} (p : Fin q → α) (x : α) :
      revise I p (fun _ : Fin 1 => x) (Retreat.placed I 0) = x := System.add _
  revert B
  rw [← update_revise f M L]
  intro B edges sys
  have got := Retreat.single o (by rwa [at_new]) (by rwa [at_new]) edges sys ok sup clean real
  rwa [update_revise,update_revise,at_new,at_new] at got

#print axioms update_revise
#print axioms retreat_one
#print axioms return_one
end GNRS.Tiles
