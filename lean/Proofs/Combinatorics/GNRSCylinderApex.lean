import Proofs.Combinatorics.GNRSCylinderSphere
import Proofs.Combinatorics.GNRSFlatTarget
import Proofs.Combinatorics.GNRSColumnGeometryPlanar
import Proofs.Combinatorics.GNRSColumnGeometryCross

/-!
# Cyclic order at the boundary of any connected subgraph of a disk

Contract the connected set to one of its vertices. The two minor
exclusions survive, hence there is a rotation whose intersection
form vanishes. Two disjoint paths alternating in the rotation at
the contracted vertex would have nonzero intersection there and
zero elsewhere. Sorting the neighbors yields the desired order.
-/

noncomputable section
open scoped Classical
namespace GNRS.Disc
open SimpleGraph Set

variable {V : Type*} {G H : SimpleGraph V} {S O T : Set V} {x y z : V}
  {L : List V} {F : Set (List V)}

/-- Enumerate a finite set by a numerical key, also for the empty set. -/
lemma by_rank [Finite V] (r : V → ℕ) (inj : Set.InjOn r T) :
    ∃ p, ∃ f : Fin p → V, Function.Injective f ∧ Set.range f = T ∧ StrictMono (r ∘ f) := by
  let W := (Set.toFinite (r '' T)).toFinset
  let g := W.orderIsoOfFin rfl
  have mem (i) : (g i).val ∈ r '' T := by exact (Set.Finite.mem_toFinset _).mp (g i).property
  choose f sub eq using mem
  have mono : StrictMono (r ∘ f) := by
    intro a b lt
    simp only [Function.comp_apply,eq]
    exact g.strictMono lt
  refine ⟨W.card,f,Function.Injective.of_comp mono.injective,?_,mono⟩
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr sub) ?_
  intro x hx
  have h : r x ∈ W := by simpa [W] using (mem_image_of_mem r hx)
  obtain ⟨i,hi⟩ := g.surjective ⟨r x,h⟩
  exact ⟨i,inj (sub i) hx ((eq i).trans (congrArg Subtype.val hi))⟩

/-- Keep the old off-set edges and join the representative z to
exactly the vertices contacting the contracted set. -/
def cone (G : SimpleGraph V) (T A : Set V) (z : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((G.Adj x y ∧ x ∈ T ∧ y ∈ T) ∨
    (x = z ∧ y ∈ A) ∨ (y = z ∧ x ∈ A))
  symm := by
    constructor
    rintro i j ⟨ne,⟨e,h,k⟩|u|v⟩
    · exact ⟨ne.symm,.inl ⟨e.symm,k,h⟩⟩
    · exact ⟨ne.symm,.inr (.inr u)⟩
    exact ⟨ne.symm,.inr (.inl v)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma cone_order [Finite V] (hz : z ∉ T) (s : Trace.TwoExcluded (cone G T O z))
    (sub : O ⊆ T) :
    ∃ p, ∃ f : Fin p → V, Function.Injective f ∧ Set.range f = O ∧ Flat.NoCross G T f := by
  let _ := Fintype.ofFinite V
  obtain ⟨D⟩ := Column.rotation_of_excluded s
  have adj (x) (hx : x ∈ O) : (cone G T O z).Adj z x :=
    ⟨fun eq => hz (eq.symm ▸ sub hx),.inr (.inl ⟨rfl,hx⟩)⟩
  obtain ⟨p,f,inj,eq,mono⟩ := by_rank _ ((D.inj z).mono (show O ⊆ _ from fun x => adj x))
  have contact (i) := adj (f i) (eq.subset (mem_range_self i))
  refine ⟨p,f,inj,eq,?_⟩
  intro i j k l a b c A B s t ac bc dis ha hc hb hd
  exact D.no_pair (G := G) hz (fun _ hx _ hy e => ⟨e.ne,.inl ⟨e,hx,hy⟩⟩)
    (contact i) (contact j) (contact k) (contact l) (mono a) (mono b) (mono c)
    ⟨A,B,s,t,ac,bc,dis,ha,hb,hc,hd⟩

/-- A connected set of a planar graph can be replaced by a single
vertex with one edge to each distinct neighbor. -/
lemma cone_planar (pl : Trace.TwoExcluded (Steiner.internal G S))
    (sub : O ⊆ S) (conn : (G.induce O).Connected) (hz : z ∈ O) :
    Trace.TwoExcluded (cone G (S \ O) (ports G (S \ O) O) z) := by
  have c : ((Steiner.internal G S).induce O).Connected :=
    conn.mono (fun i j e => ⟨e,sub i.property,sub j.property⟩)
  refine Column.excluded_absorb pl (insert z (S \ O)) O z hz c ?_ ?_ ?_
  · rintro i (h|h) m
    · exact h
    exact (h.2 m).elim
  · rintro i j ⟨_,⟨_,h,_⟩|⟨e,_⟩|⟨_,h⟩⟩
    · exact .inr h
    · exact .inl e
    exact .inr h.1
  rintro i j ⟨_,⟨e,h,k⟩|⟨a,b,w,h,e⟩|⟨a,b,w,h,e⟩⟩
  · exact .inl ⟨e,h.1,k.1⟩
  · exact .inr (.inl ⟨a,w,h,e.symm,sub h,b.1⟩)
  exact .inr (.inr ⟨a,w,h,e.symm,sub h,b.1⟩)

/-- Expose all distinct contacts in one order, also when there are
fewer than four contacts or the remaining graph is disconnected. -/
theorem Patch.around [Finite V] (h : Disc.Patch G S L F) (sub : O ⊆ S)
    (connected : (G.induce O).Connected) :
    ∃ p, ∃ f : Fin p → V, Function.Injective f ∧ Set.range f = ports G (S \ O) O ∧
      Flat.NoCross G (S \ O) f := by
  obtain ⟨z,hz⟩ := Disc.inhabited connected
  exact cone_order (z := z) (T := S \ O) (fun m => m.2 hz) (cone_planar h.planar sub connected hz) (fun _ m => m.1)


#print axioms by_rank
#print axioms cone
#print axioms cone_order
#print axioms cone_planar
#print axioms Patch.around

end GNRS.Disc
