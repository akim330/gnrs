import Proofs.Combinatorics.GNRSDiscNext

/-!
# One polygon as an open disk

Its directed edges are in bijection with its vertices by the first
projection. A corner joins the two different neighbors of each vertex.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set Relation

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {L : List V} {x y : V}

lemma nodes_ncard (nd : L.Nodup) : (nodes L).ncard = L.length := by
  classical
  have eq : nodes L = (L.toFinset : Set V) := by ext; simp
  rw [eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]

lemma Next.card (nd : L.Nodup) (long : 2 ≤ L.length) :
    {p : V × V | Next L p.1 p.2}.ncard = L.length := by
  have bij : Set.BijOn Prod.fst {p : V × V | Next L p.1 p.2} (nodes L) := by
    refine ⟨fun _ h => Next.left h, ?_, ?_⟩
    · rintro ⟨x,y⟩ (g : Next L x y) ⟨u,v⟩ (h : Next L u v) (eq : x = u)
      subst u
      exact Prod.ext rfl (g.succ h nd)
    · intro x hx
      obtain ⟨y,e⟩ := Next.out long hx
      exact ⟨(x,y),e,rfl⟩
  exact bij.ncard_eq.trans (nodes_ncard nd)

lemma uses_singleton : Uses {L} x y ↔ Next L x y := by
  simp [Uses]

lemma Faces.single (nd : L.Nodup) (long : 3 ≤ L.length) : Faces {L} := by
  refine ⟨Set.finite_singleton _,by simpa,by simpa,?_,?_⟩
  · intro _ _ f g hf hg _ _
    exact (show f = L from hf).trans (show g = L from hg).symm
  intro x y z u v
  simp only [uses_singleton] at u v
  rcases u with u|u <;> rcases v with v|v
  · rw [u.succ v nd]; exact .refl _
  · exact .symm _ _ (.rel _ _ ⟨L,rfl,v,u⟩)
  · exact .rel _ _ ⟨L,rfl,u,v⟩
  · rw [u.pred v nd]; exact .refl _

lemma Polygon.patch (p : Polygon G S L) (nd : L.Nodup) (long : 3 ≤ L.length) :
    Patch G S L {L} := by
  obtain ⟨rfl,edges⟩ := p
  refine ⟨Faces.single nd long,nd,long,Subset.rfl,
    fun x hx => ⟨x,hx,Via.refl G hx⟩, ?_, ?_⟩
  · intro x y
    rw [uses_singleton]
    refine ⟨fun e => ⟨e.left,e.right,.inr e,e.asymm nd long⟩,?_⟩
    rintro ⟨sx,sy,e|e,back⟩
    · exact (edges x sx y sy e).resolve_right back
    · exact e
  · have eq : darts {L} = {p : V × V | Next L p.1 p.2} := by
      ext; exact uses_singleton
    rw [nodes_ncard nd,eq,Next.card nd (by omega),Set.ncard_singleton]
    omega

#print axioms nodes_ncard
#print axioms Next.card
#print axioms uses_singleton
#print axioms Faces.single
#print axioms Polygon.patch
end GNRS.Disc
