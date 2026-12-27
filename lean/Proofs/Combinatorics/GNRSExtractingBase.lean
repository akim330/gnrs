import Proofs.Combinatorics.GNRSExtractingApex
import Proofs.Combinatorics.GNRSSurgeryShapeTwin

/-!
# Compressing one cell of a system

Delete W from cell i, keep K, and drop all other pieces of the cell. The
global compression of all cells is applied with every other cell kept
entirely. It changes nothing there, since a torso over an empty set is
the graph itself. In cell i it gives the graph `pressed`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Steiner Function

universe u
variable {V : Type u} {G E : SimpleGraph V} {S T Z W K : Set V} {q m t : ℕ} {i : Fin q}
  {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m} {x y : V}

/-- Completing the attachments of nothing changes nothing. -/
theorem torso_empty (E : SimpleGraph V) : torso E ∅ = E := by
  ext x y
  constructor
  · rintro ⟨_,e | ⟨C,sub,b⟩⟩
    · exact e
    obtain ⟨u,hu,_⟩ := b.left
    exact (sub hu).elim
  exact torso_edge _

/-- Between kept vertices a piece off W uses the same edges, whether or
not the graph is first restricted to the live part of the cell. -/
theorem live_body {C : Set V} (sub : K ⊆ T) (off : Disjoint K W) (hC : C ⊆ (T \ W) \ K)
    (hx : x ∈ K) (hy : y ∈ K) (b : Body E x y C) : Body (internal E (T \ W)) x y C := by
  have live {z : V} (m : z ∈ K) : z ∈ T \ W := ⟨sub m,Set.disjoint_left.mp off m⟩
  obtain ⟨u,hu,l⟩ := b.left
  obtain ⟨v,hv,r⟩ := b.right
  exact ⟨b.conn.mono fun u v e => ⟨e,(hC u.property).1,(hC v.property).1⟩,
    ⟨u,hu,l,live hx,(hC hu).1⟩,⟨v,hv,r,live hy,(hC hv).1⟩⟩

theorem pressed_iff (sub : K ⊆ T) (off : Disjoint K W) (hx : x ∈ K) (hy : y ∈ K) :
    (pressed E T W K).Adj x y ↔ (torso E ((T \ W) \ K)).Adj x y := by
  have live {z : V} (m : z ∈ K) : z ∈ T \ W := ⟨sub m,Set.disjoint_left.mp off m⟩
  constructor
  · rintro ⟨⟨ne,e | ⟨C,hC,b⟩⟩,_,_⟩
    · exact ⟨ne,.inl e.1⟩
    have in' := body_live b
    refine ⟨ne,.inr ⟨C,fun z m => ⟨in' m,(hC m).2⟩,b.conn.mono
      (show (internal E (T \ W)).induce C ≤ E.induce C from fun _ _ e => e.1),?_,?_⟩⟩
    · obtain ⟨u,hu,l⟩ := b.left
      exact ⟨u,hu,l.1⟩
    obtain ⟨v,hv,r⟩ := b.right
    exact ⟨v,hv,r.1⟩
  rintro ⟨ne,e | ⟨C,hC,b⟩⟩
  · exact ⟨⟨ne,.inl ⟨e,live hx,live hy⟩⟩,hx,hy⟩
  exact ⟨⟨ne,.inr ⟨C,fun z m => ⟨(hC m).1.1,(hC m).2⟩,live_body sub off hC hx hy b⟩⟩,hx,hy⟩

/-- The trimming of a system in which only cell i is compressed. -/
theorem Shrink.trimming [Finite V] (h : Shrink (net i) (cell i) W K)
    (sys : Surface.System G Z A cell net) (rim : nodes (f i) ⊆ K) :
    Trimming f (update cell i (cell i \ W)) net (update cell i K) := by
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩ <;> by_cases e : j = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact sys.inside j
  · subst e
    rw [update_self,update_self]
    exact fun x m => ⟨h.sub m,Set.disjoint_left.mp h.off m⟩
  · rw [update_of_ne e,update_of_ne e]
  · subst e
    rw [update_self,update_self]
    intro C hC conn
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (h.small C
      (fun z m => ⟨(hC m).1.1,(hC m).2⟩)
      (conn.mono fun u v e => ⟨e,(hC u.property).1,(hC v.property).1⟩))
    rintro x ⟨k,y,hy,e⟩
    exact ⟨k,y,hy,e,⟨h.sub k,Set.disjoint_left.mp h.off k⟩,(hC hy).1⟩
  rw [update_of_ne e,update_of_ne e]
  intro C hC conn
  obtain ⟨x,hx⟩ := inhabited conn
  exact ((hC hx).2 (hC hx).1).elim

/-- The compressed system. The new graph is the torso on the retained
vertices, and a central piece of it gives one of G. -/
theorem Shrink.base [Fintype V] (h : Shrink (net i) (cell i) W K)
    (sys : Surface.System G Z A cell net) (faith : Faithful G Z cell net)
    (no : NoBiclique G Z t) (clean : Disjoint S Z) (rim : nodes (f i) ⊆ K) :
    Base t G S Z A cell net i W K (actual G (unionCells S (update cell i K)) (Z ∪ W)) := by
  have off : Disjoint S W := by
    apply Set.disjoint_left.mpr
    intro x s w
    exact Set.disjoint_left.mp h.off (rim ((sys.meet i).subset ⟨s,h.paid w⟩)) w
  have sys' := sys.delete h.paid off
  have faith' := faith.delete h.paid fun j ne => sys.apart j i ne
  have t' := h.trimming sys rim
  obtain ⟨_,new,real,ex⟩ := sys'.actual_all t' le_rfl faith' (no.enlarge Set.subset_union_left)
  -- The two descriptions of the cell graphs agree inside each cell.
  have same : ∀ j, ∀ x ∈ update cell i K j, ∀ y ∈ update cell i K j,
      ((reduced (update cell i (cell i \ W)) (update cell i K) net j).Adj x y ↔
        (update net i (pressed (net i) (cell i) W K) j).Adj x y) := by
    intro j x hx y hy
    by_cases e : j = i
    · subst e
      rw [update_self] at hx hy
      rw [reduced,update_self,update_self,update_self]
      exact (pressed_iff h.sub h.off hx hy).symm
    rw [reduced,update_of_ne e,update_of_ne e,update_of_ne e,Set.sdiff_self,torso_empty]
  exact {
    rim := rim
    clean := Set.disjoint_union_right.mpr ⟨clean,off⟩
    sys := new.agree fun j x hx y hy => (same j x hx y hy).mp
    faith := real.agree fun j x hx y hy => (same j x hx y hy).mpr
    supp := fun _ _ e => e.2.1
    no := ex
    back := Returns.of_actual sys' t' }

#print axioms torso_empty
#print axioms live_body
#print axioms pressed_iff
#print axioms Shrink.trimming
#print axioms Shrink.base

end GNRS.Tiles
