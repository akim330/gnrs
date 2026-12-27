import Proofs.Combinatorics.GNRSStripApproach

/-!
# Separation at each of the seven levels

The deepest row forms the return frontier. The six preceding
rows form barriers, one at a time. Pick one unselected column
ahead of the entire construction, so that complementary arcs
always have a path to a remote point of the active perimeter.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z I L Y : Set V}
    {p₀ w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p₀ w h k} {m : Marks M R} {e rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q} {B : List V} {W : Blocks w q}

namespace Approach
variable (p : Approach s m e o f rev B)
include p


variable (quiet : M.Quiet W Z i)
include quiet

lemma side (lo : a < t) (hi : t < c)
    (r : Shelf U t o (f (W.near i)) (f (W.far i)) L Y) :
    BendSide (Steiner.internal G (M.area W i Z)) s.P (M.area W i Z) (s.openSide t)
      (nodes (U.wheel t).rim) (spanPath U t c (f (W.near i)) (f (W.far i)) L)
      (remote (m.block e) (W.near i).val (W.far i).val w B)
      (m.face W i e) (U.stop (c-1) (f (W.near i))) (U.stop (c-1) (f (W.far i))) := by
  have b := bracket (show (W.near i).val < (W.far i).val from W.near_lt i)
    (W.far i).isLt (m.point e (W.near i).isLt) (m.point e (W.far i).isLt) p.order
  rw [p.pin,p.pin] at b
  refine s.localize lo.le hi (fun _ h => (domain_sub _ _ _ _ _ h).1)
    (m.face_area W i e quiet) ((m.face_sub W i e).trans p.listed) (s.fence lo hi r b) ?_
  refine (Survey.spare ?_ ?_).trans r.on_rim
  · exact (M.spare W i (.inl rfl)).mono_right (p.here lo hi (W.near i))
  exact (M.spare W i (.inr (W.high i))).mono_right (p.here lo hi (W.far i))

theorem barrier (first : 0 < W.base i) (lo : a < t) (hi : t < c)
    (r : Shelf U t o (f (W.near i)) (f (W.far i)) L Y)
    (away : Disjoint (s.openSide t) I) :
    Barrier (Steiner.internal G (M.area W i Z)) I (m.face W i e) L := by
  have near : Disjoint (M.area W i Z) (nodes (U.leg t c (f (W.near i)))) :=
    (M.spare W i (.inl rfl)).mono_right (p.here lo hi (W.near i))
  have far : Disjoint (M.area W i Z) (nodes (U.leg t c (f (W.far i)))) :=
    (M.spare W i (.inr (W.high i))).mono_right (p.here lo hi (W.far i))
  apply (p.side quiet lo hi r).barrier away
  · exact fun _ h => Survey.spare near far ⟨h.1.1,h.2⟩
  intro x hm free
  let j : Fin w := ⟨0,by have := W.space i; omega⟩
  have lt : j < W.near i := first
  refine ⟨U.stop (c-1) (f j),?_,s.escape lo hi r
    (sorted_outside p.sorted lt (W.near_lt i)) x hm free⟩
  rw [← p.pin]
  exact remote_left lt (m.point e j.isLt)

theorem returns (lo : a < t) (hi : t < c)
    (away : Disjoint (s.openSide t) I) (deep : M.area W i Z ∩ nodes (U.wheel t).rim ⊆ I) :
    Nonempty (Frontier (Steiner.internal G (M.area W i Z)) I (m.face W i e) (m.face W i (!e))) := by
  obtain ⟨L,Y,r⟩ := s.shelf lo hi o (p.unique.ne (W.near_lt i).ne)
  refine ⟨(p.side quiet lo hi r).frontier away deep ?_ (s.wheel lo hi.le) ?_⟩
  · exact fun _ h => remote_other (p.opposite
      ⟨m.face_sub W i _ h.1,s.inside _ lo.le hi h.2⟩)
  have foot := (U.leg_line (a := t) (by omega) hi.le s.size (f (W.near i))).start
  exact ⟨_,U.stop_rim (by omega) (hi.le.trans s.size) (f (W.near i)),.inl (.inl foot)⟩

end Approach

/-- The deeper side includes both innermost rows. Only the part
inside the area is used. -/
structure Deep (s : Survey U S K a c) (D I : Set V) : Prop where
  row : D ∩ nodes (U.wheel (c-7)).rim ⊆ I
  away : ∀ t, c-7 ≤ t → t < c → Disjoint (s.openSide t) I

lemma Deep.off {D : Set V} (r : Deep s D I) :
    Disjoint (U.band (c-6) (c-(c-6))) I := by
  have := s.space
  have b := s.later (c-7) (by omega) (by omega)
  rw [show c-7+1 = c-6 by omega] at b
  exact (r.away _ le_rfl (by omega)).mono_left b

#print axioms Approach.side
#print axioms Approach.barrier
#print axioms Approach.returns
#print axioms Deep
#print axioms Deep.off
end GNRS.Strip
