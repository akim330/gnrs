import Proofs.Combinatorics.GNRSOpeningBridge

/-!
# The common society of the two rings

What is left of the cell inside row c, together with the ends of the
strip, forms one society. Each ring meets it only in its own near rim.
So the union with both rings is one graph on one vertex set, and either
ring is protected in it. Every edge of the compressed cell is drawn on
the new surface or belongs to this graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

omit [Fintype V] in
/-- An edge of a compressed graph starts at a live vertex. -/
theorem pressed_live {F : SimpleGraph V} (live : ∀ ⦃p q⦄, F.Adj p q → p ∉ Z) {p q : V}
    (e : (pressed F T W K).Adj p q) : p ∉ Z := by
  rcases e.1.2 with r | ⟨A,_,r⟩
  · exact live r.1
  obtain ⟨u,_,r⟩ := r.left
  exact live r.1

omit [Fintype V] in
/-- Union of the remaining society with two rings, seen from one ring. -/
theorem install_eq {N P Q : SimpleGraph V} {C A B : Set V} (hN : N ≤ internal N C)
    (hP : ∀ ⦃p q⦄, P.Adj p q → p ∈ A) :
    internal (N ⊔ P) (C ∪ A) ⊔ Q = N ⊔ P ⊔ Q ∧ C ∪ A ∪ B = C ∪ B ∪ A := by
  constructor
  · congr 1
    ext p q
    constructor
    · exact fun e => e.1
    rintro (e | e)
    · exact ⟨.inl e,.inl (hN e).2.1,.inl (hN e).2.2⟩
    exact ⟨.inr e,.inr (hP e),.inr (hP e.symm)⟩
  rw [Set.union_assoc,Set.union_comm A,← Set.union_assoc]

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

/-- The remaining society inside row c. -/
def rem (x : Extract a h W K true k room) : Set V :=
  ((K ∩ h.society) \ x.rung.T) ∪ nodes (nearOut x) ∪ nodes (nearIn x)
def remGraph (x : Extract a h W K true k room) : SimpleGraph V := internal x.net (rem x)

/-- The common society with both rings. -/
def cell : Set V := rem x ∪ y.outSet ∪ y.inSet
def graph : SimpleGraph V := remGraph x ⊔ y.outGraph ⊔ y.inGraph

theorem fronts_near : x.rung.box.fronts x.rung.X x.rung.Y ⊆
    nodes (nearOut x) ∪ nodes (nearIn x) := by
  intro v
  simp only [Corners.fronts,Depth.segment,Depth.Strip.two,Set.mem_union,mem_nodes,mem_cons,
    mem_append,mem_reverse,not_mem_nil,or_false]
  tauto

section Rings
variable (ro : Ring y.outGraph y.outSet (nearOut x) y.bareOut)
  (ri : Ring y.inGraph y.inSet (nearIn x) y.bareIn)
include ro ri

theorem rem_out : rem x ∩ y.outSet = nodes (nearOut x) := by
  apply Set.Subset.antisymm
  · rintro v ⟨(⟨p,q⟩ | p) | p,r⟩
    · rcases r with r | r
      · have rim := Halo.common h ⟨sector_core _ y.sectors.roll.roll.roll.split r,p.2⟩
        have o := (sector_outer y.out y.sectors.roll.roll.roll.split).subset ⟨r,rim⟩
        have off : v ∉ x.rung.box.seams := fun m => q (x.rung.meet.symm.subset m).1
        have hU : x.rung.box.U = _ := F.upper
        have hO : x.rung.box.O = _ := F.lower
        simp only [Corners.seams,hU,hO,y.upper,y.lower,Depth.segment,Set.mem_union,mem_nodes,
          mem_cons,mem_append,not_mem_nil,or_false,not_or] at off
        simp only [Depth.segment,Depth.Strip.two,mem_nodes,
          mem_cons,mem_append,not_mem_nil,or_false] at o ⊢
        tauto
      exact (q (F.left_sub r)).elim
    · exact p
    exact (Set.disjoint_left.mp y.rings_apart r (ri.inside p)).elim
  exact fun v p => ⟨.inl (.inr p),ro.inside p⟩

theorem rem_in : rem x ∩ y.inSet = nodes (nearIn x) := by
  apply Set.Subset.antisymm
  · rintro v ⟨(⟨p,q⟩ | p) | p,r⟩
    · rcases r with r | r
      · have rim := Halo.common h ⟨sector_core _ y.sectors.roll.split r,p.2⟩
        have o := (sector_outer y.into y.sectors.roll.split).subset ⟨r,rim⟩
        have off : v ∉ x.rung.box.seams := fun m => q (x.rung.meet.symm.subset m).1
        have hU : x.rung.box.U = _ := F.upper
        have hO : x.rung.box.O = _ := F.lower
        simp only [Corners.seams,hU,hO,y.upper,y.lower,Depth.segment,Set.mem_union,mem_nodes,
          mem_cons,mem_append,not_mem_nil,or_false,not_or] at off
        simp only [Depth.segment,Depth.Strip.two,mem_nodes,
          mem_cons,mem_append,not_mem_nil,or_false] at o ⊢
        tauto
      exact (q (F.right_sub r)).elim
    · exact (Set.disjoint_left.mp y.rings_apart (ro.inside p) r).elim
    exact p
  exact fun v p => ⟨.inr p,ri.inside p⟩

/-- Both rings are protected in the common graph. -/
def outActive {width : ℕ} {Y : Set V} {C : Channel y.outGraph width δ}
    (bi : Biconnected y.outGraph y.outSet)
    (cr : Crossing C y.outSet (nodes (nearOut x)) (nodes y.bareOut))
    (clean : Disjoint y.outSet Y) : Active y.graph y.cell Y y.bareOut width δ where
  P := y.outGraph
  K := y.outSet
  L := nearOut x
  U := C
  ring := ro
  robust := bi
  crossing := cr
  sub := fun _ m => .inl (.inr m)
  real := fun _ _ e => ⟨.inl (.inr e),.inl (.inr (ro.ends e)),.inl (.inr (ro.ends e.symm))⟩
  casing := by
    have w := ro.installed (Z := Y) (remGraph x ⊔ y.inGraph) bi (C := rem x ∪ y.inSet) (by
      rw [Set.union_inter_distrib_right,y.rem_out ro ri,y.rings_apart.symm.inter_eq,
        Set.union_empty]) clean
    have e := install_eq (N := remGraph x) (P := y.inGraph) (Q := y.outGraph) (C := rem x)
      (A := y.inSet) (B := y.outSet) (fun _ _ e => ⟨e,e.2⟩) (fun _ _ e => ri.ends e)
    rw [e.1,e.2] at w
    have eq : remGraph x ⊔ y.inGraph ⊔ y.outGraph = y.graph := sup_right_comm ..
    rwa [eq] at w

def inActive {width : ℕ} {Y : Set V} {C : Channel y.inGraph width δ}
    (bi : Biconnected y.inGraph y.inSet)
    (cr : Crossing C y.inSet (nodes (nearIn x)) (nodes y.bareIn))
    (clean : Disjoint y.inSet Y) : Active y.graph y.cell Y y.bareIn width δ where
  P := y.inGraph
  K := y.inSet
  L := nearIn x
  U := C
  ring := ri
  robust := bi
  crossing := cr
  sub := fun _ m => .inr m
  real := fun _ _ e => ⟨.inr e,.inr (ri.ends e),.inr (ri.ends e.symm)⟩
  casing := by
    have w := ri.installed (Z := Y) (remGraph x ⊔ y.outGraph) bi (C := rem x ∪ y.outSet) (by
      rw [Set.union_inter_distrib_right,y.rem_in ro ri,y.rings_apart.inter_eq,
        Set.union_empty]) clean
    have e := install_eq (N := remGraph x) (P := y.outGraph) (Q := y.inGraph) (C := rem x)
      (A := y.outSet) (B := y.inSet) (fun _ _ e => ⟨e,e.2⟩) (fun _ _ e => ro.ends e)
    rw [e.1] at w
    exact w

/-- Every edge of the compressed cell is drawn beyond row b, or in the
long strip, or it belongs to the common society. -/
theorem all_edges (u : a.Cuts D)
    (ok : Narrow G E T Z) (hc : 1 ≤ c) (cb : c < b) (bd : b ≤ d) {p q : V}
    (e : (pressed E T W K).Adj p q) :
    ((g.sheet a.robust).graph.Adj p q ∨ y.midGraph.Adj p q) ∨
      p ∈ y.cell ∧ q ∈ y.cell ∧ y.graph.Adj p q := by
  have inR {p q : V} (e : y.inGraph.Adj p q) : p ∈ y.cell ∧ q ∈ y.cell ∧ y.graph.Adj p q :=
    ⟨.inr (ri.ends e),.inr (ri.ends e.symm),.inr e⟩
  have outR {p q : V} (e : y.outGraph.Adj p q) : p ∈ y.cell ∧ q ∈ y.cell ∧ y.graph.Adj p q :=
    ⟨.inl (.inr (ro.ends e)),.inl (.inr (ro.ends e.symm)),.inl (.inr e)⟩
  have remR {p q : V} (hp : p ∈ rem x) (hq : q ∈ rem x) (e : x.net.Adj p q) :
      p ∈ y.cell ∧ q ∈ y.cell ∧ y.graph.Adj p q :=
    ⟨.inl (.inl hp),.inl (.inl hq),.inl (.inl ⟨e,hp,hq⟩)⟩
  rcases (u.pressed_collar x.trim ok hc (by omega) h x.core).edges p e.2.1 q e.2.2 e with r | r
  · by_cases f : (g.sheet a.robust).graph.Adj p q
    · exact .inl (.inl f)
    have sep : Disjoint (nodes (a.U.wheel c).rim) (nodes (a.U.wheel b).rim) :=
      a.U.apart _ (by omega) _ bd (by omega)
    have st : ((h.sheet a.robust).strip (g.sheet a.robust)).Adj p q := by
      rw [(h.sheet a.robust).strip_iff (g.sheet a.robust) sep,h.sheet_core,g.sheet_core,
        h.supported,g.supported]
      exact ⟨r,.inl f⟩
    rw [← y.sectors.four_cover.tiles] at st
    rcases st with (t | t) | (t | t)
    · exact .inl (.inr (.inl (.inl t)))
    · exact .inr (inR (.inl t))
    · exact .inl (.inr (.inr t))
    exact .inr (outR (.inl t))
  obtain ⟨hp,hq,r⟩ := r
  have near {p : V} (m : p ∈ x.rung.box.fronts x.rung.X x.rung.Y) : p ∈ rem x :=
    (fronts_near m).elim (fun m => .inl (.inr m)) .inr
  by_cases tp : p ∈ x.rung.T <;> by_cases tq : q ∈ x.rung.T
  · rcases F.edges tp tq r with t | t | t
    · exact .inr (outR (.inr (.inl ⟨r,t⟩)))
    · exact .inl (.inr (.inl (.inr (.inl ⟨r,t⟩))))
    exact .inr (inR (.inr (.inl ⟨r,t⟩)))
  · exact .inr (remR (near (x.rung.exit p tp q ⟨hq,tq⟩ r)) (.inl (.inl ⟨hq,tq⟩)) r)
  · exact .inr (remR (.inl (.inl ⟨hp,tp⟩)) (near (x.rung.exit q tq p ⟨hp,tp⟩ r.symm)) r)
  exact .inr (remR (.inl (.inl ⟨hp,tp⟩)) (.inl (.inl ⟨hq,tq⟩)) r)

end Rings
end Crest

#print axioms Crest.rem_out
#print axioms Crest.rem_in
#print axioms Crest.outActive
#print axioms Crest.inActive
#print axioms Crest.all_edges
end GNRS.Tiles
