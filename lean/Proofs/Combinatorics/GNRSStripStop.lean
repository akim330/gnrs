import Proofs.Combinatorics.GNRSDiscLine
import Proofs.Combinatorics.GNRSGridMenger

/-!
# A cut with a witness through each removed vertex

Use the finite vertex version of Menger, then minimize the
number of deleted vertices. Each deleted vertex can be restored
individually to obtain a simple path between prescribed gates.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {A B S T X Y D E : Set V}
    {k : ℕ} {x y z : V}


/-- No connection survives the deletion, with endpoints included. -/
def Stops (G : SimpleGraph V) (S T D : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ¬ Via G Dᶜ x y

namespace Stops
lemma symm (h : Stops G S T D) : Stops G T S D :=
  fun x a y b v => h y b x a v.symm

lemma from_cut (c : Grid.Separation G A B) (s : S ⊆ A) (t : T ⊆ B) :
    Stops G S T (A ∩ B) := by
  rintro x hx y hy ⟨P,sub,conn,m,n⟩
  have end' : y ∈ A := by
    apply propagate (P := fun u => u ∈ A) conn m (s hx) _ n
    intro u a v _ e au
    by_contra off
    have bv := (c.cover.superset (Set.mem_univ v)).resolve_left off
    exact c.apart u ⟨au,fun bu => sub a ⟨au,bu⟩⟩ v ⟨bv,off⟩ e
  exact sub n ⟨end',t hy⟩

/-- After the deletion misses both terminal sets, the corresponding
separation puts the two sets exclusively on the desired sides. -/
lemma separation (h : Stops G S T D) (first : Disjoint S D) (last : Disjoint T D) :
    ∃ A B, Grid.Separation G A B ∧ S ⊆ A \ B ∧ T ⊆ B \ A ∧ A ∩ B = D := by
  let L : Set V := {u | ∃ x ∈ S, Via G Dᶜ x u}
  have off : Disjoint L D := Set.disjoint_left.mpr (by
    rintro _ ⟨_,_,p⟩
    exact p.finish)
  refine ⟨L ∪ D,Lᶜ,⟨Set.eq_univ_of_forall ?_,?_⟩,?_,?_,?_⟩
  · intro x
    exact or_iff_not_imp_right.mpr fun q => .inl (not_not.mp q)
  · rintro x ⟨_,hx⟩ y ⟨hy,miss⟩ e
    obtain ⟨u,m,p⟩ := (not_not.mp hx : x ∈ L)
    exact hy ⟨u,m,p.step (fun b => miss (.inr b)) e⟩
  · intro x hx
    have l : x ∈ L := ⟨x,hx,Via.refl _ (Set.disjoint_left.mp first hx)⟩
    exact ⟨.inl l,not_not.mpr l⟩
  · intro y hy
    have l : y ∉ L := by rintro ⟨x,hx,p⟩; exact h _ hx _ hy p
    exact ⟨l,fun m => Set.disjoint_left.mp last hy (m.resolve_left l)⟩
  exact Set.Subset.antisymm (fun _ m => m.1.resolve_left m.2)
    (fun _ d => ⟨.inr d,Set.disjoint_right.mp off d⟩)

end Stops

/-- Each deleted vertex is necessary for this particular pair of gate sets. -/
structure Necessary (G : SimpleGraph V) (S T D : Set V) : Prop where
  stops : Stops G S T D
  restore : ∀ z ∈ D, ∃ x ∈ S, ∃ y ∈ T, Via G (insert z Dᶜ) x y

namespace Necessary

lemma symm (h : Necessary G S T D) : Necessary G T S D := by
  refine ⟨h.stops.symm,?_⟩
  intro z hz
  obtain ⟨x,m,y,n,p⟩ := h.restore z hz
  exact ⟨y,n,x,m,p.symm⟩

lemma path (h : Necessary G S T D) (hz : z ∈ D) :
    ∃ x ∈ S, ∃ y ∈ T, ∃ P, Line G x y P ∧ nodes P ∩ D = {z} := by
  obtain ⟨x,m,y,n,v⟩ := h.restore z hz
  obtain ⟨P,p,s⟩ := v.line
  have mid : z ∈ nodes P := by
    by_contra no
    exact h.stops x m y n (Via.along p.conn (fun _ a =>
      (s a).resolve_left fun e => no (e ▸ a)) p.start p.finish)
  exact ⟨x,m,y,n,P,p,Set.Subset.antisymm
    (fun _ a => (s a.1).resolve_right (not_not.mpr a.2))
    (Set.singleton_subset_iff.mpr ⟨mid,hz⟩)⟩

end Necessary

/-- Minimize over all small sets stopping the prescribed terminals.
If restoring z fails, deleting the smaller set D minus z works. -/
theorem necessary_of_few [Fintype V] (few : ¬ Grid.Linkage G S T k) :
    ∃ D : Set V, D.ncard < k ∧ Necessary G S T D := by
  classical
  let C := {D : Set V | D.ncard < k ∧ Stops G S T D}
  have ok : C.Nonempty := by
    by_contra no
    apply few
    apply Grid.menger
    intro A B c s t
    exact le_of_not_gt fun lt => no ⟨A ∩ B,lt,Stops.from_cut c s t⟩
  obtain ⟨D,⟨small,h⟩,least⟩ := Set.exists_min_image C Set.ncard (Set.toFinite C) ok
  refine ⟨D,small,h,?_⟩
  intro z hz
  by_contra! no
  have lt : (D \ {z}).ncard < D.ncard :=
    Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun a => (a hz).2 rfl⟩
  apply lt.not_ge
  apply least
  refine ⟨lt.trans small,?_⟩
  intro x m y n p
  apply no x m y n
  exact p.mono fun _ v => or_iff_not_imp_left.mpr fun a b => v ⟨b,a⟩

#print axioms Stops
#print axioms Stops.symm
#print axioms Stops.from_cut
#print axioms Stops.separation
#print axioms Necessary
#print axioms Necessary.symm
#print axioms Necessary.path
#print axioms necessary_of_few
end GNRS.Strip
