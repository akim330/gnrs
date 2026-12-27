import Proofs.Combinatorics.GNRSStripLanding

/-!
# A protected attachment reaches one of the two banks

Stay in the common planar side until hitting the chosen inner
level. If that happens, the live row leads to a marked contact
from which the appropriate leg takes the route back to the rim.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p w h k} {m : Marks M R} {W : Blocks w q}
    {i j l : Fin q} {A B : List V} {x y : V} {e rev : Bool} {o : Fin n}
    {f : Fin w → Fin n}

namespace Approach
variable (u : Approach s m e o f rev B) (lo : a < t) (hi : t < c)
include u lo hi

lemma arrive_row (screen : M.Quiet W Z i) (free : Disjoint (nodes (U.wheel t).rim) Z)
    (test : Receives s m) (r : Via s.P (routeSet s M W Z i t) x y)
    (start : y ∈ M.area W i Z) (on : y ∈ (U.wheel t).rim) :
    ∃ e, Landing s m W Z i t x e := by
  have sub : nodes (U.wheel t).rim ⊆ S \ Z :=
    fun _ m => ⟨s.available (.inl ⟨t,lo.le,by omega,m⟩),Set.disjoint_left.mp free m⟩
  have hit := u.hit lo hi (by have := W.space i; omega)
  obtain ⟨v,z,D,cut,conn,a,b,mark⟩ := screen.on_buffer sub (U.wheel t).circuit.connected on start hit
  obtain ⟨j,valid,p⟩ := Buffered.locate (sub (cut b)).1 z
  obtain ⟨e,o,f,rev,B,u',leg⟩ := test t lo hi j v (cut b) p
  have row := s.planar lo hi.le (B := D) (fun _ m => .inl ⟨t,le_rfl,by omega,cut m⟩) conn
  refine ⟨e,u'.land lo hi valid leg (r.trans (Via.along row ?_ a b))⟩
  exact fun _ m => ⟨.inr (.inl ⟨t,le_rfl,by omega,cut m⟩),fun h => .inr (mark ⟨m,h⟩)⟩

theorem arrive (screen : M.Quiet W Z i) (free : Disjoint (nodes (U.wheel t).rim) Z)
    (test : Receives s m) (paid : x ∈ Z) (inside : x ∈ s.openSide t)
    (meet : M.sees W Z i x) : ∃ e, Landing s m W Z i t x e := by
  have height := W.stop i
  have order := W.ordered i
  obtain ⟨D,sub,conn,a,b⟩ := screen.reaches m e meet
  have society : D ⊆ S :=
    fun _ h => (sub h).elim (fun eq => eq.symm ▸ meet.1) (fun m => (Belt.inside_area m).1)
  have move := first_exit (Y := nodes (U.wheel t).rim) conn a inside b
    (fun _ m _ h v => s.step t lo.le hi v (society m) (society h))
  have ok : D ∩ (s.openSide t ∪ nodes (U.wheel t).rim) ⊆ routeSet s M W Z i t := by
    rintro y ⟨h,q⟩
    refine ⟨q.imp_right (fun z => .inl ⟨t,le_rfl,by omega,z⟩),?_⟩
    intro m
    rcases sub h with rfl|b
    · exact .inl paid
    exact .inr ((M.layers W).mono (by decide : 1 ≤ 2) le_rfl i (Belt.mark_area b m))
  rcases move with p|⟨z,m,p⟩
  · let j : Fin w := ⟨W.left i,by omega⟩
    have near : Buffered W i j := by
      have lim := W.high i
      constructor
      · change W.left i-2 ≤ W.left i
        omega
      change W.left i ≤ (W.far i).val
      omega
    exact ⟨e,⟨o,f,rev,B,u⟩,j,near,p.mono (fun _ h => ok ⟨h.1,.inl h.2⟩)⟩
  have zs := sub p.finish.1
  rcases zs with rfl|y
  · exact (Set.disjoint_left.mp free m paid).elim
  exact u.arrive_row lo hi screen free test (p.mono ok) y m

#print axioms arrive_row
#print axioms arrive
end Approach
end GNRS.Strip
