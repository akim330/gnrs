import Proofs.Combinatorics.GNRSColumnGeometryGlue
import Proofs.Combinatorics.GNRSColumnGeometryCompress

/-!
# Separating a graph into two smaller minors

Use a separator of minimum cardinality at most two. If it has two
vertices, they both touch every component of the opposite interior.
Contract one such component to provide the virtual edge. This is why
the two smaller rotations required by gluing can be obtained from
the same excluded-minor hypothesis as the original graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph Problem Trace Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A B C S : Set V}
  {x y : V}

/-- Pick a nonempty component with no edges to the rest of B.
Minimality of a nonempty closed set forces connectivity. -/
lemma closed_component (G : SimpleGraph V) (ne : B.Nonempty) :
    ∃ D ⊆ B, (G.induce D).Connected ∧ ∀ i ∈ D, ∀ j ∈ B, G.Adj i j → j ∈ D := by
  let candidates : Set (Set V) :=
    {D | D ⊆ B ∧ D.Nonempty ∧ ∀ i ∈ D, ∀ j ∈ B, G.Adj i j → j ∈ D}
  have has : candidates.Nonempty := ⟨B,Subset.rfl,ne,fun _ _ _ h _ => h⟩
  obtain ⟨D,⟨sub,nonempty,closed⟩,least⟩ := Set.exists_min_image candidates
    Set.ncard (toFinite _) has
  have : Nonempty D := Set.nonempty_coe_sort.mpr nonempty
  refine ⟨D,sub,⟨?_⟩,closed⟩
  by_contra bad
  obtain ⟨U,cut⟩ := cut_exists bad
  have hu : U ∈ candidates := ⟨cut.sub.trans sub,cut.inside,fun i hi j hj e =>
    cut.closed hi (closed i (cut.sub hi) j hj e) e⟩
  obtain ⟨w,hw,nw⟩ := cut.outside
  exact (Set.ncard_lt_ncard (show U ⊂ D from ⟨cut.sub,fun h => nw (h hw)⟩)).not_ge (least U hu)

namespace Seam
variable (P : Seam G A B C)
include P

/-- Delete the other boundary vertex. Connectivity requires an edge
from the closed component to the surviving boundary vertex. -/
lemma border {D : Set V} (conn : Robust G S 2) (sub : B ⊆ S) (sub' : C ⊆ S)
    (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) (hd : D ⊆ B) (nonempty : D.Nonempty)
    (closed : ∀ i ∈ D, ∀ j ∈ B, G.Adj i j → j ∈ D) : ∃ v ∈ D, G.Adj x v := by
  have inc : D ⊆ S \ {y} := fun _ hi => ⟨sub (hd hi),fun h => P.right.outside hy (h ▸ hd hi)⟩
  obtain ⟨i,hi,j,⟨hj,nj⟩,e⟩ := edge_exits (conn {y} (by simp)) inc nonempty
    ⟨x,⟨sub' hx,ne⟩,fun h => P.right.outside hx (hd h)⟩
  have mem := (P.right.closed (hd hi) e).resolve_left (fun h => nj (closed _ hi _ h e))
  rw [P.left.pair_set hx hy ne] at mem
  have eq := (Set.mem_insert_iff.mp mem).resolve_right hj.2
  exact ⟨i,hi,eq ▸ e.symm⟩

/-- The virtual edge can be obtained as a minor of the original graph. -/
lemma panel_excluded (ex : TwoExcluded G) (sub : B ⊆ S) (sub' : C ⊆ S)
    (neB : B.Nonempty) (rob : C.ncard = 2 → Robust G S 2) :
    TwoExcluded (panel G A C) := by
  rcases P.left.size.eq_or_lt with eq | small
  · obtain ⟨x,y,ne,eqC⟩ := Set.ncard_eq_two.mp eq
    have hx : x ∈ C := by rw [eqC]; simp
    have hy : y ∈ C := by rw [eqC]; simp
    obtain ⟨D,hd,conn,closed⟩ := closed_component G neB
    have nd : D.Nonempty := Set.nonempty_coe_sort.mp conn.nonempty
    obtain ⟨i,hi,xi⟩ := P.border (rob eq) sub sub' hx hy ne hd nd closed
    obtain ⟨j,hj,yj⟩ := P.border (rob eq) sub sub' hy hx ne.symm hd nd closed
    have join := connected_induce_union (induce_one G x).preconnected conn.preconnected
      (show x ∈ ({x} : Set V) from rfl) hi xi
    refine excluded_absorb ex (A ∪ C) ({x} ∪ D) x (.inl rfl) join ?_
      (fun _ _ e => e.2.1) ?_
    · rintro v hv (vx | vd)
      · exact vx
      exact (hv.elim (fun m => Set.disjoint_left.mp P.dis m (hd vd))
        (fun m => P.right.outside m (hd vd))).elim
    · intro u v e
      rcases e.2.2.2 with old | ⟨hu,hv⟩
      · exact .inl old
      rw [eqC] at hu hv
      simp only [mem_insert_iff,mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with h | h
      · exact (e.ne h.symm).elim
      · exact .inr (.inl ⟨rfl,j,.inr hj,h.symm ▸ yj.symm⟩)
      · exact .inr (.inr ⟨h,j,.inr hj,yj.symm⟩)
      · exact (e.ne h.symm).elim
  refine excluded_subgraph ex ?_
  intro i j e
  exact e.2.2.2.resolve_right fun h => e.ne
    (Set.ncard_le_one_iff_subsingleton.mp (by omega : C.ncard ≤ 1) h.1 h.2)

end Seam

/-- Vertices not in the current set are isolated. -/
def Supported (G : SimpleGraph V) (S : Set V) := ∀ ⦃x y⦄, G.Adj x y → x ∈ S

/-- A minimum separator can be taken inside the current set. -/
lemma separator_exists (bad : ¬ Robust G S 3) :
    ∃ C ⊆ S, C.ncard ≤ 2 ∧ (C.ncard = 2 → Robust G S 2) ∧
      ¬ (G.induce (S \ C)).Preconnected := by
  let family := {T : Set V | ¬ (G.induce (S \ T)).Preconnected}
  unfold Robust at bad
  push Not at bad
  obtain ⟨U,hu,dis⟩ := bad
  obtain ⟨T,ht,min⟩ := Set.exists_min_image family Set.ncard (toFinite _) ⟨U,dis⟩
  have le := (Set.ncard_le_ncard (Set.inter_subset_right (s := S) (t := T))).trans
    (min U dis)
  refine ⟨S ∩ T,inter_subset_left,by omega,?_,?_⟩
  · intro eq X lt
    by_contra nc
    have m := (Set.ncard_le_ncard (Set.inter_subset_right (s := S) (t := T))).trans
      (min X nc)
    omega
  · have e : S \ (S ∩ T) = S \ T := by ext; simp
    exact congrArg (fun Q => ¬(G.induce Q).Preconnected) e.symm ▸
      (show ¬(G.induce (S \ T)).Preconnected from ht)

/-- The non-three-connected case of the induction. The completed
sides each use strictly fewer vertex labels and exclude both minors. -/
theorem rotation_of_cut (sup : Supported G S) (ex : TwoExcluded G)
    (bad : ¬ Robust G S 3)
    (ih : ∀ (H : SimpleGraph V) (U : Set V), U.ncard < S.ncard → Supported H U →
      TwoExcluded H → Nonempty (Rotation H)) : Nonempty (Rotation G) := by
  obtain ⟨C,cs,size,rob,disc⟩ := separator_exists bad
  obtain ⟨A,cut⟩ := cut_exists disc
  let B := (S \ C) \ A
  have ac : Disjoint A C := Set.disjoint_left.mpr fun _ hi => (cut.sub hi).2
  have bc : Disjoint B C := Set.disjoint_left.mpr fun _ hi => hi.1.2
  have ab : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha
  have sa : A ⊆ S := cut.sub.trans sdiff_subset
  have sb : B ⊆ S := fun _ h => h.1.1
  have seam : Seam G A B C := by
    refine ⟨⟨ac,size,?_⟩,⟨bc,size,?_⟩,ab,?_⟩
    · intro i j hi e
      by_cases h : j ∈ C
      · exact .inr h
      exact .inl (cut.closed hi ⟨sup e.symm,h⟩ e)
    · intro i j hi e
      by_cases h : j ∈ C
      · exact .inr h
      exact .inl ⟨⟨sup e.symm,h⟩,fun hj => hi.2 (cut.closed hj hi.1 e.symm)⟩
    · intro i j e
      by_cases hi : i ∈ C
      · exact .inr hi
      by_cases ha : i ∈ A
      · exact .inl (.inl ha)
      exact .inl (.inr ⟨⟨sup e,hi⟩,ha⟩)
  have small {I J : Set V} (side : Seam G I J C) (si : I ⊆ S)
      (sj : J ⊆ S) (nj : J.Nonempty) : Nonempty (Rotation (panel G I C)) := by
    obtain ⟨j,hj⟩ := nj
    refine ih _ (I ∪ C) (Set.ncard_lt_ncard ⟨union_subset si cs,?_⟩)
      (fun _ _ e => e.2.1) (side.panel_excluded ex sj cs ⟨j,hj⟩ rob)
    exact fun h => (h (sj hj)).elim (fun hi => Set.disjoint_left.mp side.dis hi hj)
      (fun hc => side.right.outside hc hj)
  exact seam.glue (small seam sa sb cut.outside) (small seam.flip sb sa cut.inside)

#print axioms closed_component
#print axioms Seam.border
#print axioms Seam.panel_excluded
#print axioms separator_exists
#print axioms rotation_of_cut

end GNRS.Column
