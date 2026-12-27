import Proofs.Combinatorics.GNRSTilesMerge

/-!
# Sewing preassembled disks

The boundary calculation on the old names is sufficient.
Identify the ordinary names and leave each drawing's own
auxiliary vertices separate.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Depth Depth.Strip List

universe u
variable {V : Type u} {G H P : SimpleGraph V}
  {S T K D : Set V} {d n q m : ℕ} {A B C F : Set (List V)}
  {L M N X Y U O W Z I J I' J' W' : List V} {a b c r e f g h x y : V}

theorem sew_disk (s : Surface S A d) (w : Disk G T L) (join : Sewing S T A B L q)
    (count : n+1 = d+q) :
    ∃ s' : Surface (S ∪ T) B n, ∀ x y, s'.Edge x y ↔ s.Edge x y ∨ G.Adj x y := by
  have data : Surface.JoinData S T A {L} B d 1 n := by
    refine ⟨join.common,?_,?_,?_⟩
    · intro x m
      obtain ⟨y,r,h⟩ := join.meet m.1 m.2
      exact ⟨y,r,rim_one.mpr h⟩
    · intro x y
      rw [rim_one]
      exact join.update x y
    have eq : Surface.sharedRims A {L} =
        {p : V × V | Rim A p.1 p.2 ∧ Border L p.1 p.2} :=
      Set.ext fun _ => and_congr Iff.rfl rim_one
    rw [eq]
    have := join.paths
    omega
  obtain ⟨z,edge⟩ := w.model
  obtain ⟨s',edges⟩ := s.merge z data
  exact ⟨s',fun x y => (edges x y).trans (or_congr Iff.rfl (edge x y))⟩

variable [Finite V]

theorem Disk.join (old : Disk G S (two a W b O)) (fresh : Disk H T (two a U b W.reverse))
    (meet : S ∩ T = nodes (Depth.segment a W b))
    (first : 0 < O.length) (second : 0 < U.length) :
    Disk (G ⊔ H) (S ∪ T) (two a U b O) := by
  obtain ⟨s,edges⟩ := old.model
  obtain ⟨nd,h⟩ := seam old.nd fresh.nd old.inside fresh.inside meet first second
  obtain ⟨t,m⟩ := sew_disk s fresh h (show 1+1 = 1+1 from rfl)
  refine ⟨nd,by simp [two]; omega,t,?_⟩
  exact fun x y => (m x y).trans (or_congr (edges x y) Iff.rfl)

theorem Row.join (s : Row G S a U b W c O r L)
    (t : Row H T b X e M f Y c W.reverse)
    (meet : S ∩ T = nodes (Depth.segment b W c)) :
    Row (G ⊔ H) (S ∪ T) a (U ++ b :: X) e M f (Y ++ c :: O) r L := by
  have eq : four b X e M f Y c W.reverse =
      two b (X ++ e :: (M ++ f :: Y)) c W.reverse := by simp [four,two]
  change Disk H T (four b X e M f Y c W.reverse) at t
  rw [eq] at t
  exact ((s.reorder (.inl right_first)).join t meet (by simp) (by simp)).reorder
    (.inl joined.symm)

#print axioms sew_disk
#print axioms Disk.join
#print axioms Row.join

end GNRS.Tiles
