import Proofs.Combinatorics.GNRSStripInner

/-!
# Preserving arbitrary interior connections under the two cuts

A family of interior connections reaching the selected upper open
arc is added to the protected terminals at both cuts. Its vertices
remain on both retained sides, and the new paths are disjoint from
all of them. The number of prescribed connections is unrestricted.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {G : SimpleGraph V} {K B X Y E R C : Set V} {d : Corners V}
    {a c : V} {P Q O W : List V}

lemma guide_union (g : Disc.Access G B R) (h : Disc.Access G E R) :
    Disc.Access G (B ∪ E) R := by
  rintro x (v|v)
  · obtain ⟨t,r,p⟩ := g x v
    exact ⟨t,r,p.mono subset_union_left⟩
  obtain ⟨t,r,p⟩ := h x v
  exact ⟨t,r,p.mono subset_union_right⟩

lemma guide_more (g : Disc.Access G B R) (u : R ⊆ C) : Disc.Access G B C := by
  intro x m
  obtain ⟨t,r,p⟩ := g x m
  exact ⟨t,u r,p⟩

lemma keep_extra (g : Disc.Access G E (nodes O)) (sub : E ⊆ K) (off : Disjoint (nodes P) E) :
    E ⊆ retain G K P O := by
  intro x m
  obtain ⟨t,r,p⟩ := g x m
  exact .inr ⟨t,r,p.mono (fun _ v => ⟨sub v,Set.disjoint_right.mp off v⟩)⟩

namespace Seeds
variable (s : Seeds G K d B X Y)
include s

lemma protect_right [Finite V] (f : Frame G K d.rim) (sub : E ⊆ K)
    (extra : Disc.Access G E (nodes d.U)) (off : Disjoint X E) :
    ∃ P, Slice G K d.b d.c d.W d.firstArc P ∧
      Disjoint (nodes P) (B ∪ Y) ∧ Disjoint (nodes P) E ∧ E ⊆ d.middle G K P := by
  have frame := f.rotate d.first_rotation
  have u : nodes d.U ⊆ nodes d.firstArc := by
    intro x m
    simp only [Corners.firstArc,mem_nodes,List.mem_append,List.mem_cons]
    exact .inr (.inr (.inr (.inr m)))
  have guard := guide_more s.guide
    (Set.union_subset_union (Subset.rfl : nodes d.W ⊆ _) d.first_n)
  have g : Disc.Access G Y (nodes d.W ∪ nodes d.firstArc) :=
    fun _ y => ⟨d.r,.inr d.first_r,Via.along s.left.conn Subset.rfl y s.left.left⟩
  have guide := guide_union (guide_union guard g) (guide_more extra (u.trans subset_union_right))
  have start : Via G (K \ (nodes d.W ∪ nodes d.firstArc ∪ (B ∪ Y ∪ E))) d.b d.c := by
    refine Via.along s.right.conn ?_ s.right.left s.right.right
    intro v hv
    refine ⟨s.right.sub hv,?_⟩
    rintro (m|(b|y)|e)
    · have old : v ∈ nodes d.rim := by
        rw [rotated_nodes d.first_rotation]
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (m.imp_right (List.mem_cons_of_mem _)))
      have ne := terminal_off frame.nd m
      exact (s.right.ends _ hv old).elim ne.1 ne.2
    · exact Set.disjoint_left.mp s.offX b hv
    · exact Set.disjoint_left.mp s.dis hv y
    exact Set.disjoint_left.mp off hv e
  obtain ⟨P,p,h⟩ := cut frame s.first (List.ne_nil_of_mem (mem_nodes.mp d.first_r))
    (union_subset (union_subset s.out s.left.sub) sub) guide start
  obtain ⟨h1,h2⟩ := Set.disjoint_union_right.mp h
  exact ⟨P,p,h1,h2,keep_extra (guide_more extra u) sub h2⟩

theorem preserve [Finite V] (f : Frame G K d.rim) (sub : E ⊆ K)
    (extra : Disc.Access G E (nodes d.U)) (x : Disjoint X E) (y : Disjoint Y E) :
    ∃ P Q, Slices G K d P Q ∧ Disjoint B (d.final G K P Q) ∧
      E ⊆ d.final G K P Q ∧ Disjoint (nodes P ∪ nodes Q) E := by
  obtain ⟨P,t,off,pe,kept⟩ := s.protect_right f sub extra x
  obtain ⟨offB,offY⟩ := Set.disjoint_union_right.mp off
  let M := d.middle G K P
  have r : d.r ∈ M := .inr (t.right_sub d.first_r)
  have keep : Y ⊆ M := stays s.left.sub s.left.conn s.left.left r offY
  have first := t.right_frame.rotate (d.second_rotation P)
  have survive := survives t s.out offB s.guide
  have ne : d.secondArc P ≠ [] :=
    List.ne_nil_of_mem (List.mem_append_left _ (List.mem_append_right _ t.chord.start))
  have reach : Disc.Access G E (nodes (d.secondArc P)) :=
    guide_more extra (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
  have start : Via G (M \ (nodes d.N ∪ nodes (d.secondArc P) ∪ ((B ∩ M) ∪ E))) d.r d.a := by
    refine Via.along s.left.conn ?_ s.left.left s.left.right
    intro v hv
    refine ⟨keep hv,?_⟩
    rintro (m|b|e)
    · have old := d.second_old m (Set.disjoint_right.mp offY hv)
      have inside : v ∈ nodes d.rim := by
        rw [rotated_nodes d.old_order]
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (old.imp_right (List.mem_cons_of_mem _)))
      have diff := terminal_off (f.rotate d.old_order).nd old
      exact (s.left.ends _ hv inside).elim diff.1 diff.2
    · exact Set.disjoint_left.mp s.offY b.1 hv
    exact Set.disjoint_left.mp y hv e
  have guide : Disc.Access G ((B ∩ M) ∪ E) (nodes d.N ∪ nodes (d.secondArc P)) :=
    guide_union (guide_more survive subset_union_left) (guide_more reach subset_union_right)
  obtain ⟨Q,q,apart⟩ := cut first s.second ne (union_subset inter_subset_right kept) guide start
  obtain ⟨keepB,keepE⟩ := Set.disjoint_union_right.mp apart
  refine ⟨P,Q,⟨t,q⟩,?_,keep_extra reach kept keepE,
    Set.disjoint_union_left.mpr ⟨pe,keepE⟩⟩
  exact Set.disjoint_left.mpr fun _ b h =>
    Set.disjoint_left.mp (gone q inter_subset_right keepB survive) ⟨b,q.side.sub h⟩ h

end Seeds

#print axioms guide_union
#print axioms guide_more
#print axioms keep_extra
#print axioms Seeds.protect_right
#print axioms Seeds.preserve
end GNRS.Strip
