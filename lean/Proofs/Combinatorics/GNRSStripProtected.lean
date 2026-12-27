import Proofs.Combinatorics.GNRSStripThreads

/-!
# A patch with protected central bars

Keep all prescribed internal bars during the two stable cuts,
then transfer the patch to the global compression. The witnesses
identify the exact traces of the original bars on the new patch.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V I J : Type*} {G : SimpleGraph V} {S D K A T X Y : Set V}
    {d : Corners V} {P Q : List V} {B : I → Set V} {E : J → Set V} {a b : J → V}

/-- Keep the precise identity of the two new flank vertex sets
in addition to the disk produced by the two cuts. -/
lemma Slices.carve_fronts [Finite V] (s : Slices G K d P Q) :
    ∃ U W F, Carve G K d (d.final G K P Q) U W F ∧
      d.fronts U W = nodes P ∪ nodes Q := by
  have ne : d.b ≠ d.c := fun eq =>
    (List.nodup_cons.mp s.first.frame.nd).1
      (List.mem_append_right _ (List.mem_cons.mpr (.inl eq)))
  have ne' : d.r ≠ d.a := fun eq =>
    (List.nodup_cons.mp s.second.frame.nd).1
      (List.mem_append_right _ (List.mem_cons.mpr (.inl eq)))
  obtain ⟨X,rfl⟩ := path_form s.first.chord.first s.first.chord.last ne
  obtain ⟨Y,rfl⟩ := path_form s.second.chord.first s.second.chord.last ne'
  have f := s.second.right_frame.rotate (d.final_rotation X Y)
  have long : 3 ≤ (d.patch X Y).length := by simp [Corners.patch,Depth.Strip.four]; omega
  obtain ⟨T,h⟩ := f.patch long
  refine ⟨X,Y,T,⟨s.sub,h,Set.Subset.antisymm s.old ?_,fun _ hx _ hy e => s.exits hx hy e,
    s.first.chord.toLine,s.second.chord.toLine,f⟩,rfl⟩
  refine subset_inter ?_ ?_
  · have sub := f.inside
    rw [d.patch_nodes] at sub
    exact subset_union_left.trans sub
  rw [d.rim_nodes]
  exact subset_union_left

/-- Exactly the same local assumptions suffice when the space
between the chosen bars must retain a specified network of bars. -/
theorem Wall.preserve [Finite V] (w : Wall G D d B X Y) (sub : D ⊆ S)
    (inside : nodes d.rim ⊆ D) (nd : d.rim.Nodup) (clear : Clear G D d.rim)
    (safe : Safe G S D d.seams B)
    (bars : ∀ j, Thread G D (nodes d.rim) (a j) (b j) (E j))
    (start : ∀ j, a j ∈ d.U)
    (right : ∀ j, Disjoint X (E j)) (left : ∀ j, Disjoint Y (E j)) :
    ∃ A T P Q F, Piece G S D d A T P Q F ∧ ∀ j,
      Thread (torso G (S \ A)) T (nodes (d.patch P Q)) (a j) (b j) (E j ∩ T) ∧
      Disjoint (d.fronts P Q) (E j ∩ T) := by
  obtain ⟨K,rim,ks,small,robust,quiet⟩ := clear.compress inside
  have f : Frame (torso G (D \ K)) K d.rim := ⟨nd,rim,quiet,robust⟩
  obtain ⟨L,R,s,off,kept,diff⟩ := (w.seeds rim).preserve f
    (reserve_le K E) (reserve_guide rim bars start) (reserve_dis K right) (reserve_dis K left)
  obtain ⟨P,Q,F,c,eq⟩ := s.carve_fronts
  have z := (c.near (B := fun i => B i ∩ K) off).trans (zone_lift ks small (w.full rim))
  obtain ⟨A,t⟩ := transfer safe sub ks small w.inside w.arms (w.hit rim) z
  refine ⟨A,_,P,Q,F,⟨t.keeps_out,rim.trans t.keeps,t.inside,t.small,
    c.sub.trans ks,t.carve c⟩,?_⟩
  intro j
  have take : E j ∩ K ⊆ reserve K E := Set.subset_iUnion (fun k => E k ∩ K) j
  exact t.thread c (bars j) rim (take.trans kept) (eq ▸ diff.mono_right take)

#print axioms Slices.carve_fronts
#print axioms Wall.preserve
end GNRS.Strip
