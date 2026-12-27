import Proofs.Combinatorics.GNRSStripIntact

/-!
# Restriction of a strip to the graph on its society

The graph used for the clique test may include extra rows outside
the society. Its compression, both stable cuts, and its actual
polygonal patch depend only on adjacencies in the society.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set

variable {V : Type*} {G H : SimpleGraph V} {S R Z D A T : Set V}
    {x y : V} {d : Corners V} {X Y : List V} {F : Set (List V)}

/-- A local agreement of two graphs. -/
def Agrees (G H : SimpleGraph V) (S : Set V) :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y

namespace Agrees
variable (u : Agrees G H S)
include u

lemma symm : Agrees H G S := fun _ h _ k => (u _ h _ k).symm

lemma mono (s : D ⊆ S) : Agrees G H D :=
  fun _ h _ k => u _ (s h) _ (s k)

lemma link (s : D ⊆ S) (m : x ∈ S) (n : y ∈ S) (p : Link G D x y) :
    Link H D x y := by
  rcases p with e|⟨B,b,c,⟨j,t,jt⟩,⟨l,k,lk⟩⟩
  · exact .inl ((u _ m _ n).mp e)
  have q := b.trans s
  exact .inr ⟨B,b,c.mono (fun x y e => (u x (q x.property) y (q y.property)).mp e),
    ⟨j,t,(u _ m _ (q t)).mp jt⟩,⟨l,k,(u _ n _ (q k)).mp lk⟩⟩

lemma graph (s : D ⊆ S) : Agrees (torso G D) (torso H D) S :=
  fun _ m _ n => and_congr_right' ⟨u.link s m n,u.symm.link s m n⟩

lemma small (s : A ⊆ S) (h : Small G S A) : Small H S A := by
  intro B b c
  have q := b.trans Set.sdiff_subset
  have eq : ports H A B = ports G A B := by
    ext x
    constructor
    · rintro ⟨m,y,n,e⟩
      exact ⟨m,y,n,(u _ (s m) _ (q n)).mpr e⟩
    rintro ⟨m,y,n,e⟩
    exact ⟨m,y,n,(u _ (s m) _ (q n)).mp e⟩
  rw [eq]
  exact h B b (c.mono fun x y e => (u x (q x.property) y (q y.property)).mpr e)

lemma carve (h : Carve G S d T X Y F) : Carve H S d T X Y F := by
  have local' := u.symm.mono h.sub
  refine ⟨h.sub,agree_patch h.patch local',h.meet,?_,
    change_line h.right (fun _ m => h.stays (.inr (.inl m))) local',
    change_line h.left (fun _ m => h.stays (.inr (.inr m))) local',
    change_frame h.frame local'⟩
  exact fun _ m _ n e => h.exit _ m _ n ((u _ (h.sub m) _ n.1).mpr e)

end Agrees

theorem Insert.restrict (h : Insert G S R Z d A T X Y F) (u : Agrees G H S) :
    Insert H S R Z d A T X Y F := by
  have agree := u.mono (Set.sdiff_subset (s := S) (t := Z))
  exact ⟨h.retain,h.sub,agree.small h.sub h.small,
    ((agree.graph Set.sdiff_subset).mono h.sub).carve h.disk,h.meet⟩

#print axioms Agrees
#print axioms Agrees.symm
#print axioms Agrees.mono
#print axioms Agrees.link
#print axioms Agrees.graph
#print axioms Agrees.small
#print axioms Agrees.carve
#print axioms Insert.restrict
end GNRS.Strip
