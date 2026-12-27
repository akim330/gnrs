import Proofs.Combinatorics.GNRSStripJoined

/-!
# Opposite approaches on distinct wheels

The two collars can have different numbers of columns and
different base heights. Each active perimeter occupies a whole
wheel in its own channel. Its separation from the other wheel
replaces comparison of angular intervals.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R J Z : Set V}
    {p w h k n d a c q n' d' a' c' : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {T : Channel G n' d'} {z : Survey T S J a' c'}
    {M : Belt G S p w h k} {m : Marks M R} {rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q} {A B : List V} {W : Blocks w q}
    {b : Fin n'} {g : Fin w → Fin n'}


namespace Survey

variable (s : Survey U S K a c)
include s

lemma active : nodes (U.wheel c).rim ⊆ K := by
  have := s.space
  exact (s.side (t := a) le_rfl (by omega) le_rfl).trans (s.inside _ le_rfl (by omega))

lemma active_order {rev : Bool} (rot : (U.wheel c).rim ~r Channel.read rev A) :
    nodes A ⊆ K := by
  rw [← Channel.nodes_read rev A]
  exact fun _ h => s.active (rot.mem_iff.mpr h)

lemma trim {L : Set V} (sep : Disjoint K L) :
    U.band (a+1) (c-(a+1)) ∩ (nodes (U.wheel c).rim ∪ L) ⊆ nodes (U.wheel c).rim :=
  fun _ m => m.2.resolve_right
    (Set.disjoint_left.mp sep (s.interior (by omega) (by have := s.space; omega) m.1))

end Survey

theorem Joined.two {B : Fin w → Set V}
    {m : Marks M (nodes (U.wheel c).rim ∪ nodes (T.wheel c').rim)}
    (s : Survey U S K a c) (z : Survey T S J a' c') (dis : Disjoint K J)
    (bands : Disjoint (U.band a (c-a)) (T.band a' (c'-a')))
    (up : StrictMono (Bend.clock o ∘ f)) (down : Channel.Sorted b g rev)
    (first : U.Assigned c f false (m.pin true) (m.block true))
    (second : T.Assigned c' g rev (m.pin false) (m.block false))
    (bars : ∀ i : Fin w, Channel.Trace G (U.band a (c-a) ∪ T.band a' (c'-a')) (B i)
      (U.stop (a-1) (f i)) (T.stop (a'-1) (g i))
      (U.leg a c (f i)) (T.leg a' c' (g i)) (m.bar i.val))
    (rot : (U.wheel c).rim ~r arc (m.block true) 0 w)
    (rot' : (T.wheel c').rim ~r Channel.read rev (arc (m.block false) 0 w)) :
    Joined s z m o b f g rev := by
  have h (i) := Approach.trace_on (bars i)
  refine ⟨?_,?_,Approach.separate s z dis,Approach.separate z s dis.symm,
    fun _ _ _ _ => dis.mono (hold_inside s) (hold_inside z)⟩
  · apply Approach.attach (B := []) s m true (show Channel.Sorted o f false from up) first
      (by rw [List.append_nil]; exact rot) _ (fun i => (h i).1)
      (s.trim (dis.mono_right z.active))
    · intro t lo hi l r i x m'
      have sub := Approach.sector_band lo hi _ _ m'.1
      exact ((h i).2.2 ⟨m'.2,.inl sub⟩).resolve_right fun u =>
        Set.disjoint_left.mp bands sub
          (T.leg_band z.pos (by have := z.space; omega) z.size (g i) u)
    exact fun _ u => (Set.disjoint_left.mp dis u.2 (z.active_order rot' u.1)).elim
  have trim := z.trim (dis.symm.mono_right s.active)
  rw [union_comm (nodes (T.wheel c').rim)] at trim
  apply Approach.attach (B := []) z m false down second (by rw [List.append_nil]; exact rot')
    _ (fun i => (h i).2.1) trim
  · intro t lo hi l r i x m'
    have sub := Approach.sector_band lo hi _ _ m'.1
    exact ((h i).2.2 ⟨m'.2,.inr sub⟩).resolve_left fun u =>
      Set.disjoint_right.mp bands sub
        (U.leg_band s.pos (by have := s.space; omega) s.size (f i) u)
  have top := s.active_order (rev := false) (A := arc (m.block true) 0 w) rot
  exact fun _ u => (Set.disjoint_left.mp dis (top u.1) u.2).elim

#print axioms Survey.active
#print axioms Survey.active_order
#print axioms Survey.trim
#print axioms Joined.two
end GNRS.Strip
