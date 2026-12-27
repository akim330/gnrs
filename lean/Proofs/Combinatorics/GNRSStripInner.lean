import Proofs.Combinatorics.GNRSStripOutput

/-!
# Every strictly internal bar starts on the retained upper arc

This permits preservation of an arbitrary prescribed number of
middle bars when the stable side paths are chosen.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {L P Q U : List V} {x y a b : V}

lemma no_reverse (nd : L.Nodup) (m : [x,y] <+ L) (n : [y,x] <+ L) : False := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (m.subset (by simp : x ∈ [x,y]))
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (m.subset (by simp : y ∈ [_,y]))
  exact ((pair_indices nd).mp m).not_ge ((pair_indices nd).mp n).le

lemma between_mem (nd : L.Nodup) (e : L = P ++ Depth.segment a U b ++ Q)
    (l : [a,x] <+ L) (r : [x,b] <+ L) : x ∈ U := by
  have h := l.subset (by simp : x ∈ [a,x])
  rw [e] at h
  rcases List.mem_append.mp h with m|m
  · rcases List.mem_append.mp m with k|k
    · exfalso; apply no_reverse nd l
      rw [e]
      exact List.sublist_append_of_sublist_left ((List.singleton_sublist.mpr k).append
        (List.singleton_sublist.mpr (by simp [Depth.segment])))
    simp only [Depth.segment,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at k
    rcases k with rfl|t|rfl
    · exact (no_reverse nd l l).elim
    · exact t
    exact (no_reverse nd r r).elim
  exfalso; apply no_reverse nd r
  rw [e]
  exact (List.singleton_sublist.mpr (List.mem_append_right _ (by simp [Depth.segment]))).append
    (List.singleton_sublist.mpr m)

variable {G : SimpleGraph V} {S R : Set V} {p w h k : ℕ}
    {M : Belt G S p w h k} {m : Marks M R} {l i j r t : ℕ}
    {d : Corners V}

lemma Label.inner (z : Label m l i j r d) (lo : i < t) (hi : t < j) :
    m.pin true t ∈ d.U ∧ m.pin false t ∈ d.O := by
  have n := z.order
  have mid (s : Bool) {P U Q : List V}
      (e : arc (m.block s) l (r+1) = P ++ Depth.segment (m.pin s i) U (m.pin s j) ++ Q) :
      m.pin s t ∈ U :=
    between_mem (m.arc_nd s n.2.2.2) e
      (arc_pair n.1.le lo (by omega) (m.point s (by omega)) (m.point s (by omega)))
      (arc_pair (by omega) hi (by omega) (m.point s (by omega)) (m.point s (by omega)))
  obtain ⟨A,C,e⟩ := z.upper
  obtain ⟨B,D,f⟩ := z.lower
  rw [z.a,z.b] at e
  rw [z.c,z.low] at f
  exact ⟨mid true e,List.mem_reverse.mp (mid false f)⟩

#print axioms no_reverse
#print axioms between_mem
#print axioms Label.inner
end GNRS.Strip
