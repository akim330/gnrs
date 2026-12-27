import Proofs.Combinatorics.GNRSStripSlices

/-!
# A polygonal patch for the retained strip

The two stable cuts inherit the no-cross and robustness hypotheses.
Read the resulting frame at the first upper corner and convert it
to an actual disk. The disk meets the old boundary exactly in the
two seams. Its only possible edges to the residual graph start on
the two exposed side paths.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {G : SimpleGraph V} {K B T : Set V} {d : Corners V}
    {P Q X Y : List V} {F : Set (List V)}

/-- The two seams are the only old rim vertices used. All exits
are on the new side paths. The actual paths are kept in the data. -/
structure Carve (G : SimpleGraph V) (K : Set V) (d : Corners V) (T : Set V)
    (X Y : List V) (F : Set (List V)) : Prop where
  sub : T ⊆ K
  patch : Patch G T (d.patch X Y) F
  meet : T ∩ nodes d.rim = d.seams
  exit : ∀ x ∈ T, ∀ y ∈ K \ T, G.Adj x y → x ∈ d.fronts X Y
  right : Line G d.b d.c (Depth.segment d.b X d.c)
  left : Line G d.r d.a (Depth.segment d.r Y d.a)
  frame : Frame G T (d.patch X Y)

namespace Slices
variable (s : Slices G K d P Q)
include s

lemma sub : d.final G K P Q ⊆ K := s.second.side.sub.trans s.first.side.sub

lemma old : d.final G K P Q ∩ nodes d.rim ⊆ d.seams := by
  rintro v ⟨h,t⟩
  rw [d.rim_nodes] at t
  rcases t with m|w|n
  · exact m
  · exact (Set.disjoint_left.mp (drop_old s.first) w (s.second.side.sub h)).elim
  exact (Set.disjoint_left.mp (drop_old s.second) n h).elim

lemma exits {x y : V} (hx : x ∈ d.final G K P Q) (hy : y ∈ K \ d.final G K P Q)
    (e : G.Adj x y) : x ∈ nodes P ∪ nodes Q := by
  by_contra out
  have ym := right_closed (s.second.side.sub hx) (fun t => out (.inl t)) hy.1 e
  exact hy.2 (right_closed hx (fun t => out (.inr t)) ym e)

theorem carve [Finite V] :
    ∃ X Y F, Carve G K d (d.final G K P Q) X Y F := by
  have ne : d.b ≠ d.c := by
    intro eq
    have := (List.nodup_cons.mp s.first.frame.nd).1
    exact this (List.mem_append_right _ (List.mem_cons.mpr (.inl eq)))
  have ne' : d.r ≠ d.a := by
    intro eq
    have := (List.nodup_cons.mp s.second.frame.nd).1
    exact this (List.mem_append_right _ (List.mem_cons.mpr (.inl eq)))
  obtain ⟨X,rfl⟩ := path_form s.first.chord.first s.first.chord.last ne
  obtain ⟨Y,rfl⟩ := path_form s.second.chord.first s.second.chord.last ne'
  have f := s.second.right_frame.rotate (d.final_rotation X Y)
  have long : 3 ≤ (d.patch X Y).length := by simp [Corners.patch,Depth.Strip.four]; omega
  obtain ⟨T,h⟩ := f.patch long
  refine ⟨X,Y,T,s.sub,h,Set.Subset.antisymm s.old ?_,fun _ hx _ hy e => s.exits hx hy e,
    s.first.chord.toLine,s.second.chord.toLine,f⟩
  refine subset_inter ?_ ?_
  · have sub := f.inside
    rw [d.patch_nodes] at sub
    exact subset_union_left.trans sub
  rw [d.rim_nodes]
  exact subset_union_left

end Slices

namespace Carve
variable (c : Carve G K d T X Y F)
include c

lemma stays : d.seams ∪ d.fronts X Y ⊆ T := by
  rw [← d.patch_nodes]
  exact c.patch.inside

lemma reaches : Disc.Access G T d.seams := by
  intro x hx
  obtain ⟨y,hy,t⟩ := c.patch.access x hx
  rw [d.patch_nodes] at hy
  rcases hy with old|r|l
  · exact ⟨y,old,t⟩
  · have sub : nodes (Depth.segment d.b X d.c) ⊆ T := fun _ h => c.stays (.inr (.inl h))
    have endp : d.b ∈ d.seams := .inl (by simp [Depth.segment])
    exact ⟨d.b,endp,t.trans (Via.along c.right.conn sub r c.right.start)⟩
  have sub : nodes (Depth.segment d.r Y d.a) ⊆ T := fun _ h => c.stays (.inr (.inr h))
  have endp : d.r ∈ d.seams := .inr (by simp [Depth.segment])
  exact ⟨d.r,endp,t.trans (Via.along c.left.conn sub l c.left.start)⟩

lemma near {I : Type*} {B : I → Set V} (off : Disjoint (⋃ i, B i) T) :
    T ⊆ zone G K d.seams B := by
  intro x hx
  obtain ⟨y,m,t⟩ := c.reaches x hx
  exact ⟨y,m,t.mono (fun _ h => ⟨c.sub h,Set.disjoint_right.mp off h⟩)⟩

end Carve
#print axioms Carve
#print axioms Slices.sub
#print axioms Slices.old
#print axioms Slices.exits
#print axioms Slices.carve
#print axioms Carve.stays
#print axioms Carve.reaches
#print axioms Carve.near
end GNRS.Strip
