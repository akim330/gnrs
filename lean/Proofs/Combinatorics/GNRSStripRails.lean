import Proofs.Combinatorics.GNRSStripArrive

/-!
# Guard columns between simultaneous windows

A planar route testing one window uses no marked vertex of
another clean window. At one deeper level, join two selected
guard columns. This is a fence which all tests on other windows
must avoid, including their common starting vertex.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p w h k} {m : Marks M R} {W : Blocks w q}
    {i j l : Fin q} {A B : List V} {x y : V} {e rev : Bool} {o : Fin n}
    {f : Fin w → Fin n}


/-- The central guard column in a window. -/
def Blocks.center (W : Blocks w q) (i : Fin q) : Fin w :=
  ⟨W.left i,by have := W.stop i; have := W.ordered i; omega⟩

lemma Blocks.center_mem (W : Blocks w q) (i : Fin q) : Buffered W i (W.center i) := by
  constructor
  · change W.left i-2 ≤ W.left i
    omega
  change W.left i ≤ (W.far i).val
  rw [W.high]
  have := W.ordered i
  omega

lemma Blocks.before (lt : i < j) {u v : Fin w} (first : Buffered W i u)
    (second : Buffered W j v) : u < v :=
  lt_of_le_of_lt first.2 (lt_of_lt_of_le (W.order lt) second.1)

lemma Blocks.center_lt (W : Blocks w q) (lt : i < j) : W.center i < W.center j :=
  Blocks.before lt (W.center_mem _) (W.center_mem _)

namespace Survey
variable (s : Survey U S K a c) (lo : a+1 < t) (hi : t < c)

lemma other_mark (clean : M.Quiet W Z j) (ne : i ≠ j) {v : Fin w}
    (in' : Buffered W j v) : Disjoint (routeSet s M W Z i t) (M.cell v.val k) := by
  apply Set.disjoint_left.mpr
  intro x r m
  have near := in'.whole M m
  have mark := M.marked v.isLt (by have := M.below; omega) m
  exact (r.2 mark).elim (Set.disjoint_left.mp clean.clean.clear near)
    (Set.disjoint_right.mp ((M.layers W).apart _ _ ne) near)

include lo hi
lemma under : Disjoint (routeSet s M W Z i t) (nodes (U.wheel (t-1)).rim) := by
  have cd := s.size
  apply Set.disjoint_left.mpr
  rintro x ⟨m|m,_⟩ h
  · exact Set.disjoint_left.mp (s.earlier _ (by omega) hi _ (by omega)) m h
  rcases m with ⟨u,l,b,e⟩|⟨u,l,b,j,e⟩
  · exact Set.disjoint_left.mp (U.apart u (by omega) _ (by omega) (by omega)) e h
  exact Set.disjoint_left.mp (U.clear u (by omega) j _ (by omega)) e h

end Survey

namespace Approach
variable (u : Approach s m e o f rev B) (lo : a+1 < t) (hi : t < c)
  (first : M.Quiet W Z j) (last : M.Quiet W Z l)
include u lo hi first last

/-- In this test the two guards are in distinct whole windows,
leaving ample room for the pin on each side. -/
lemma avoid (left : i ≠ j) (right : i ≠ l) {L : Set V}
    (sub : L ⊆ nodes (U.wheel (t-1)).rim) :
    routeSet s M W Z i t ⊆
      (spanPath U (t-1) c (f (W.center j)) (f (W.center l)) L)ᶜ := by
  rintro x r ((a|a)|a)
  · exact Set.disjoint_left.mp (s.other_mark first left (W.center_mem _)) r
      (u.here (by omega) (by omega) (W.center j) a)
  · exact Set.disjoint_left.mp (s.under lo hi) r (sub a)
  exact Set.disjoint_left.mp (s.other_mark last right (W.center_mem _)) r
    (u.here (by omega) (by omega) (W.center l) a)

end Approach

namespace Landing
variable {r : Fin q}

/-- The two guards bracket the first of two putative contacts
with the same bank. The fence forces their routes to be disjoint. -/
theorem impossible (lo : a+1 < t) (hi : t < c)
    (first : M.Quiet W Z j) (last : M.Quiet W Z l)
    (ji : j < i) (il : i < l) (lr : l < r)
    (p : Landing s m W Z i t x e) (q : Landing s m W Z r t x e) : False := by
  obtain ⟨o,f,v,B,u⟩ := p.access
  obtain ⟨b,k,path⟩ := p.pin
  obtain ⟨d,hb,road⟩ := q.pin
  have jl := ji.trans il
  have order := W.center_lt jl
  obtain ⟨L,Y,h⟩ := s.shelf (t := t-1) (by omega) (by omega) o (u.unique.ne order.ne)
  have z := bracket (show (W.center j).val < (W.center l).val from order) (W.center l).isLt
    (m.point e (W.center j).isLt) (m.point e (W.center l).isLt) u.order
  rw [u.pin,u.pin] at z
  have barrier := s.fence (t := t-1) (by omega) (by omega) h z
  have one := u.avoid lo hi first last ji.ne.symm il.ne h.on_rim
  have two := u.avoid lo hi first last (jl.trans lr).ne.symm lr.ne.symm h.on_rim
  refine barrier.between ?_ ?_ ((path.symm.mono one).trans (road.mono two))
  · exact arc_mem.mpr ⟨b.val,Blocks.before ji (W.center_mem j) k,
      Blocks.before il k (W.center_mem l),m.point e b.isLt⟩
  exact remote_right (Blocks.before lr (W.center_mem l) hb) d.isLt (m.point e d.isLt)

end Landing
#print axioms Blocks.center
#print axioms Blocks.center_mem
#print axioms Blocks.before
#print axioms Blocks.center_lt
#print axioms Survey.other_mark
#print axioms Survey.under
#print axioms Approach.avoid
#print axioms Landing.impossible
end GNRS.Strip
