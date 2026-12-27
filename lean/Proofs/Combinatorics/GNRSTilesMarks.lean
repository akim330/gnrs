import Proofs.Combinatorics.GNRSTilesCoverage
import Proofs.Combinatorics.GNRSStripIntact

/-!
# Applying stable ladder cuts to an inserted strip

Work in the actual torso after small components have been removed.
The bar reserves are exactly the surviving traces supplied by the
strip selection theorem. The two bank orders follow from the
selected window's labelling.
-/

noncomputable section
open scoped Classical
namespace GNRS.Strip
open SimpleGraph List Disc Set

universe u
variable {V : Type u} {G : SimpleGraph V}
  {X Y : List V} {S R Z A T : Set V} {d : Corners V} {F : Set (List V)}
  {p w h k l r a b i j : ℕ} {M : Belt G S p w h k} {m : Marks M R}

/-- The four-corner record using the actual exposed flanks. -/
def Corners.box (d : Corners V) (X Y : List V) : Corners V :=
  {d with W := X, N := Y}

/-- The protected vertices of one interior bar. -/
def Marks.trace (m : Marks M R) (T : Set V) (i : ℕ) := nodes (m.bar i) ∩ T

namespace Label
variable (z : Label m l a b r d)
include z

theorem top_order (ai : a < i) (ij : i < j) (jb : j < b) :
    [m.pin true i,m.pin true j] <+ d.U := by
  have n := z.order
  obtain ⟨L,P,h⟩ := z.upper
  refine Ear.pair_restrict (m.arc_nd true n.2.2.2) ?_ (z.inner ai (ij.trans jb)).1
    (z.inner (ai.trans ij) jb).1 (arc_pair (l := l) (r := r+1) (by omega) ij (by omega)
      (m.point true (by omega)) (m.point true (by omega)))
  rw [h]
  exact List.sublist_append_of_sublist_left (List.sublist_append_of_sublist_right
    ((List.sublist_append_left ..).cons _))

theorem bottom_order (ai : a < i) (ij : i < j) (jb : j < b) :
    [m.pin false j,m.pin false i] <+ d.O := by
  have n := z.order
  obtain ⟨L,P,h⟩ := z.lower
  have t : [m.pin false i,m.pin false j] <+ d.O.reverse := by
    refine Ear.pair_restrict (m.arc_nd false n.2.2.2) ?_
      (List.mem_reverse.mpr (z.inner ai (ij.trans jb)).2)
      (List.mem_reverse.mpr (z.inner (ai.trans ij) jb).2)
      (arc_pair (l := l) (r := r+1) (by omega) ij (by omega) (m.point false (by omega)) (m.point false (by omega)))
    rw [h]
    exact List.sublist_append_of_sublist_left (List.sublist_append_of_sublist_right
      ((List.sublist_append_left ..).cons _))
  simpa using t.reverse

end Label

namespace Insert
variable (e : Insert G S R Z d A T X Y F) (z : Label m l a b r d)
  (intact : m.Intact a b d Z A T X Y)
include e z intact

/-- The protected strip supplies a ladder in its exact torso. -/
theorem ladder : Tiles.Ladder (torso G ((S \ Z) \ A)) T (d.box X Y) a b m.pin (m.trace T) := by
  refine ⟨e.disk.frame,fun t at' tb => (intact t at' tb).1,?_,
    fun t at' tb => (z.inner at' tb).1,fun t at' tb => (z.inner at' tb).2,
    fun _ _ ai ij jb => z.top_order ai ij jb,fun _ _ ai ij jb => z.bottom_order ai ij jb⟩
  intro i j ai ij jb
  have n := z.order
  exact (m.bar_dis (by omega : i < w) (by omega : j < w) ij.ne).mono
    Set.inter_subset_left Set.inter_subset_left

/-- Any two interior positions work, with all other bars retained. -/
theorem division [Finite V] (ai : a < i) (ij : i < j) (jb : j < b) :
    Nonempty (Tiles.Division (torso G ((S \ Z) \ A)) T (d.box X Y) a b i j m.pin (m.trace T)) :=
  (e.ladder z intact).divide ai ij jb

end Insert

#print axioms Corners.box
#print axioms Marks.trace
#print axioms Label.top_order
#print axioms Label.bottom_order
#print axioms Insert.ladder
#print axioms Insert.division

end GNRS.Strip
