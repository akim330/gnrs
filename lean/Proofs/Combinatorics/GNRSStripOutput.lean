import Proofs.Combinatorics.GNRSStripAssemble
import Proofs.Combinatorics.GNRSDepthResidual

/-!
# The disk patch relative to the entire old perimeter

All active rim vertices not deleted as apices are retained by
the compression. The patch meets the old perimeter precisely on
the selected two subarcs. Its only exits in the compressed graph
are the two exposed side paths.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {G : SimpleGraph V} {S R Z A T : Set V} {p w h k n : ℕ}
    {M : Belt G S p w h k} {m : Marks M R} {a b : ℕ} {i : Fin n}
    {U : Blocks w n} {d : Corners V} {X Y : List V} {F : Set (List V)}

/-- A strip in the actual compressed graph after apex deletion. -/
structure Insert (G : SimpleGraph V) (S R Z : Set V) (d : Corners V)
    (A T : Set V) (X Y : List V) (F : Set (List V)) : Prop where
  retain : R \ Z ⊆ A
  sub : A ⊆ S \ Z
  small : Small G (S \ Z) A
  disk : Carve (torso G ((S \ Z) \ A)) A d T X Y F
  meet : T ∩ R = d.seams

namespace Marks
variable (m : Marks M R)
include m in
lemma rim_sub : R ⊆ S := by
  intro x hx
  obtain ⟨i,hi,p⟩ := m.full x hx
  exact M.inside hi p

lemma rim_area (q : M.Quiet U Z i) :
    M.area U i Z ∩ R = nodes (m.rim (U.left i-1) (U.right i+1+1)) := by
  have lim := U.stop i
  ext v
  rw [mem_nodes,m.mem_rim (by omega)]
  constructor
  · rintro ⟨u,r⟩
    obtain ⟨j,hj,c⟩ := m.full v r
    obtain ⟨x,l,h,m⟩ := M.dom_mark U u (M.toMesh.marked hj (by have := M.below; omega) c)
    exact ⟨r,x,l,by omega,m⟩
  rintro ⟨r,x,l,h,m⟩
  exact ⟨M.dom_cell U q l (by omega) m,r⟩
end Marks

lemma Piece.insert (e : Piece G (S \ Z) (M.area U i Z) d A T X Y F)
    (q : M.Quiet U Z i) (l : Label m (U.left i-1) a b (U.right i+1) d) :
    Insert G S R Z d A T X Y F := by
  have eq : M.area U i Z ∩ R = nodes d.rim :=
    (m.rim_area q).trans (rotated_nodes l.rim.symm)
  refine ⟨?_,e.inside,e.small,e.disk,?_⟩
  · rintro x ⟨r,hx⟩
    by_cases t : x ∈ M.area U i Z
    · apply e.rim
      rw [← eq]
      exact ⟨t,r⟩
    exact e.out ⟨⟨m.rim_sub r,hx⟩,t⟩
  rw [← e.disk.meet,← eq,← Set.inter_assoc,Set.inter_eq_self_of_subset_left e.within]

theorem Marks.insert [Finite V] (m : Marks M R) (q : M.Quiet U Z i)
    (z : Position U i a b) (l : Label m (U.left i-1) a b (U.right i+1) d)
    (clear : Clear G (M.area U i Z) (m.rim (U.left i-1) (U.right i+1+1))) :
    ∃ A T X Y F, Insert G S R Z d A T X Y F := by
  obtain ⟨A,T,X,Y,F,e⟩ := (l.window z).piece q (clear.rotated l.rim.symm)
  exact ⟨A,T,X,Y,F,e.insert q l⟩

namespace Insert
variable (e : Insert G S R Z d A T X Y F)
include e

theorem fit : Depth.Surface.BanksFit (A ∪ (Z ∩ S)) T (Z ∩ S) (d.fronts X Y)
    (torso G ((S \ Z) \ A)) (torso G ((S \ Z) \ A)) := by
  refine ⟨subset_union_right,fun _ _ _ _ h => h,?_⟩
  rintro x hx y ⟨⟨u,out⟩,ne⟩ adj
  exact e.disk.exit x hx.1 y ⟨u.resolve_right ne,out⟩ adj

end Insert
#print axioms Insert
#print axioms Marks.rim_sub
#print axioms Marks.rim_area
#print axioms Piece.insert
#print axioms Marks.insert
#print axioms Insert.fit
end GNRS.Strip
