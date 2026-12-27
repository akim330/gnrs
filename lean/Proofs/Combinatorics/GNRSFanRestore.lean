import Proofs.Combinatorics.GNRSFanBasic

/-!
# Restoring the apex on the near side in Step 15

In the graph with the apex deleted, the near side contains all the
neighbors of the apex. Its vertices can each be reached from one of
these neighbors. Restoring the apex joins the near side into one
component and does not enlarge its intersection with the far side.
-/

namespace GNRS.Fan
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {z : V} {Y : Set V}
  {A B : Set ↥(({z} : Set V)ᶜ)}

/-- The target remains on the far side when the apex lies outside it. -/
theorem restore_right (hz : z ∉ Y) (right : Subtype.val ⁻¹' Y ⊆ B) :
    Y ⊆ Subtype.val '' B := by
  intro y hy
  have hyz : y ≠ z := fun e => hz (e ▸ hy)
  exact ⟨⟨y,hyz⟩,right hy,rfl⟩

/-- Add the apex only to the near side. All edges incident to it stay
on that side, and every vertex there can now reach the apex. -/
theorem restore (sep : Grid.Separation (G.induce {z}ᶜ) A B)
    (left : Subtype.val ⁻¹' G.neighborSet z ⊆ A)
    (root : ∀ v ∈ A, ∃ x ∈ (Subtype.val ⁻¹' G.neighborSet z),
      Disc.Via (G.induce {z}ᶜ) A x v) :
    let A' := insert z (Subtype.val '' A)
    let B' := Subtype.val '' B
    Grid.Separation G A' B' ∧ (G.induce A').Connected ∧
      G.neighborSet z ⊆ A' ∧ z ∈ A' \ B' ∧ A' ∩ B' = Subtype.val '' (A ∩ B) := by
  let A' := insert z (Subtype.val '' A)
  let B' := Subtype.val '' B
  have near : z ∈ A' := mem_insert _ _
  have far : z ∉ B' := by
    rintro ⟨u,_,eq⟩
    exact u.property eq
  have incl {v} (h : v ∈ A) : v.val ∈ A' := .inr ⟨v,h,rfl⟩
  have nbr : G.neighborSet z ⊆ A' := by
    intro v hv
    have e : G.Adj z v := hv
    exact incl (v := ⟨v,e.ne'⟩) (left hv)
  refine ⟨⟨?_,?_⟩,?_,nbr,⟨near,far⟩,?_⟩
  · apply eq_univ_of_forall
    intro v
    by_cases eq : v = z
    · exact .inl (eq.symm ▸ near)
    let u : ↥(({z} : Set V)ᶜ) := ⟨v,eq⟩
    have cov : u ∈ A ∪ B := sep.cover.symm ▸ mem_univ u
    exact cov.imp (fun h => incl h) (fun h => ⟨u,h,rfl⟩)
  · rintro x ⟨hx,nx⟩ y ⟨⟨v,hv,rfl⟩,ny⟩ e
    rcases hx with rfl | ⟨u,hu,rfl⟩
    · exact ny (nbr e)
    exact sep.apart u ⟨hu,fun h => nx ⟨u,h,rfl⟩⟩ v ⟨hv,fun h => ny (incl h)⟩ e
  · apply Disc.Via.gather near
    rintro y (rfl | ⟨v,hv,rfl⟩)
    · exact Disc.Via.refl G near
    obtain ⟨x,hx,C,sub,conn,cx,cv⟩ := root v hv
    -- Start with the edge to the chosen neighbor and propagate reachability
    -- through its connected witness, taking values in the ambient graph.
    exact Disc.propagate conn (P := fun u => Disc.Via G A' z u.val) cx
      ((Disc.Via.refl G near).step (incl (sub cx)) hx)
      (fun _ _ _ h e p => p.step (incl (sub h)) e) cv
  · rw [insert_inter_of_notMem far, image_inter Subtype.val_injective]

#print axioms restore_right
#print axioms restore
end GNRS.Fan
