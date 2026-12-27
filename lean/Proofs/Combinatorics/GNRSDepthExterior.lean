import Proofs.Combinatorics.GNRSDepthOutside

/-!
# Sealing the remaining graph as one vortex

This proof allows the disk to be assembled from many pieces.
Only the resulting polygonal disk, its edge boundary, and the
small attachment property of the removed components enter the
argument. No global no-cross hypothesis is needed here.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Structure
variable {G H : SimpleGraph V} {Z D S C : Set V} {a n k : ℕ}
  {f : Fin n → V} {x y : V}

namespace Boundary
variable (b : Boundary G Z D f H) (contain : Set.range f ⊆ S)


include b in
theorem conn
    (h : Flap G Set.univ (unionCells S (fun _ : Fin 1 => exterior D f) ∪ Z) C) :
    (H.induce C).Connected := by
  have le : G.induce C ≤ H.induce C := by
    intro x y e
    obtain ⟨hx,off,_⟩ := interior h x.property
    exact (b _ hx.1 off _ (interior h y.property).2.2 e).2
  exact h.conn.mono le

include b contain in
theorem contacts
    (h : Flap G Set.univ (unionCells S (fun _ : Fin 1 => exterior D f) ∪ Z) C) :
    rim G (unionCells S (fun _ : Fin 1 => exterior D f)) C \ Z ⊆ Disc.ports H S C := by
  rintro x ⟨⟨hx,y,hy,e⟩,off⟩
  obtain ⟨yd,clear,_⟩ := interior h hy
  obtain ⟨xd,edge⟩ := b y yd.1 clear x off e.symm
  exact ⟨belongs contain hx xd,y,hy,edge.symm⟩

include b contain in
theorem holes [Finite V] (small : Disc.Small H D S)
    (h : Flap G Set.univ (unionCells S (fun _ : Fin 1 => exterior D f) ∪ Z) C) :
    let A := rim G (unionCells S (fun _ : Fin 1 => exterior D f)) C \ Z
    A ⊆ S ∧ A.ncard ≤ 3 ∧ (Disc.torso H (D \ S)).IsClique A := by
  have sub := b.contacts contain h
  have interiorSub : C ⊆ D \ S := fun _ m => (interior h m).1
  refine ⟨fun _ m => (sub m).1,
    (Set.ncard_le_ncard sub).trans (small C interiorSub (b.conn h)),?_⟩
  intro x hx y hy ne
  exact ⟨ne,.inr ⟨C,interiorSub,b.conn h,(sub hx).2,(sub hy).2⟩⟩

variable {F : Set (List V)}
  (P : Disc.Patch (Disc.torso H (D \ S)) S (List.ofFn f) F)

include P in
theorem ports : Set.range f ⊆ S := (Circle.nodes_eq f).symm.subset.trans P.inside

/-- Attach the entire exterior to the one capped perimeter. -/
def realize [Finite V] (s : S ⊆ D) (small : Disc.Small H D S)
    (apex : Z.ncard ≤ a) (depth : Bounded (outside G Z D H) f k) :
    Patch G a 0 1 k where
  toCap := Circle.cap P
  Z := Z
  apices := apex
  cell _ := exterior D f
  vortex _ := outside G Z D H
  disjoint _ _ ne := (ne (Subsingleton.elim (α := Fin 1) _ _)).elim
  ports i j := .inr ⟨j,rfl⟩
  meets _ _ hx hy := hx.resolve_left (fun h => h (s hy))
  depth _ := depth
  edges x hx y hy e := by
    rcases b.edges (ports P) x hx y hy e with ⟨sx,sy,g⟩ | ext
    · exact .inl ⟨sx,sy,Circle.base P (Disc.torso_edge _ g)⟩
    exact .inr ⟨(0 : Fin 1),ext⟩
  holes _ h := by
    obtain ⟨sub,count,clique⟩ := b.holes (ports P) small h
    exact ⟨sub,count,fun _ hx _ hy ne => Circle.base P (clique hx hy ne)⟩

#print axioms conn
#print axioms contacts
#print axioms holes
#print axioms ports
#print axioms realize

end Boundary
end GNRS.Depth
