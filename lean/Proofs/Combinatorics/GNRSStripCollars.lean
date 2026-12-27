import Proofs.Combinatorics.GNRSStripSix

/-!
# The two collars required in a strip window

The return row on each side lies beyond the six usable levels.
On a common wheel these two rows coincide. On distinct wheels
the two open regions avoid the opposite return row.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z I J : Set V}
    {p w h k n d a c q n' d' a' c' : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {T : Channel G n' d'} {z : Survey T S J a' c'}
    {M : Belt G S p w h k} {m : Marks M R} {rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q} {A B : List V} {W : Blocks w q}
    {b : Fin n'} {g : Fin w → Fin n'}

/-- Only the set of vertices matters on the opposite bank. -/
def Frontier.turn (p : Frontier G I A B) : Frontier G I A B.reverse :=
  {p with opposite := by rw [nodes_reverse]; exact p.opposite}

namespace Approach

variable (left : Approach s m true o f false A) (right : Approach z m false b g rev B)
include left right

lemma collars_of_deep (quiet : M.Quiet W Z i) (first : 0 < W.base i)
    (wide : 6 ≤ W.count i)
    (clean : Disjoint (heldPart U a c o f W i ∪ heldPart T a' c' b g W i) Z)
    (sub : I ⊆ M.area W i Z \ R) (top : Deep s (M.area W i Z) I)
    (bot : Deep z (M.area W i Z) I) : Nonempty (m.Collars W i Z) := by
  have up := s.space
  have down := z.space
  obtain ⟨u⟩ := left.returns quiet (by omega : a < c-7) (by omega)
    (top.away _ le_rfl (by omega)) top.row
  obtain ⟨v⟩ := right.returns quiet (by omega : a' < c'-7) (by omega)
    (bot.away _ le_rfl (by omega)) bot.row
  obtain ⟨l,p,h⟩ := left.six quiet first wide (clean.mono_left subset_union_left) top
  obtain ⟨r,q,k⟩ := right.six quiet first wide (clean.mono_left subset_union_right) bot
  refine ⟨⟨I,sub,u.turn,?_,l,r,?_,h,fun i => (k i).flip⟩⟩
  · have x := v.flip.turn
    rw [List.reverse_reverse] at x
    exact x
  intro x y
  rw [p,q]
  exact Blocks.halves wide x y

/-- Each near part misses the opposite return row. -/
def Behind (s : Survey U S K a c) (Y : Set V) : Prop :=
  ∀ t, c-7 ≤ t → t < c → Disjoint (s.openSide t) Y

theorem collars (quiet : M.Quiet W Z i) (first : 0 < W.base i)
    (wide : 6 ≤ W.count i)
    (clean : Disjoint (heldPart U a c o f W i ∪ heldPart T a' c' b g W i) Z)
    (up : Behind s (nodes (T.wheel (c'-7)).rim))
    (down : Behind z (nodes (U.wheel (c-7)).rim)) : Nonempty (m.Collars W i Z) := by
  let I := M.area W i Z ∩ (nodes (U.wheel (c-7)).rim ∪ nodes (T.wheel (c'-7)).rim)
  have one := s.space
  have two := z.space
  apply left.collars_of_deep (I := I) right quiet first wide clean
  · rintro x ⟨u,h|h⟩
    · exact ⟨u,Set.disjoint_left.mp (left.off (by omega) (by omega)) h⟩
    exact ⟨u,Set.disjoint_left.mp (right.off (by omega) (by omega)) h⟩
  · refine ⟨fun _ m => ⟨m.1,.inl m.2⟩,?_⟩
    intro t lo hi
    exact (Set.disjoint_union_right.mpr
      ⟨s.earlier _ (by omega) hi _ lo,up t lo hi⟩).mono_right inter_subset_right
  refine ⟨fun _ m => ⟨m.1,.inr m.2⟩,?_⟩
  intro t lo hi
  exact (Set.disjoint_union_right.mpr
    ⟨down t lo hi,z.earlier _ (by omega) hi _ lo⟩).mono_right inter_subset_right

omit left right in
lemma common (s : Survey U S K a c) : Behind s (nodes (U.wheel (c-7)).rim) := by
  have := s.space
  exact fun _ lo hi => s.earlier _ (by omega) hi _ lo

omit left right in
lemma separate (s : Survey U S K a c) (z : Survey T S J a' c') (d : Disjoint K J) :
    Behind s (nodes (T.wheel (c'-7)).rim) := by
  have := s.space
  have := z.space
  intro t lo hi
  exact d.mono (s.inside t (by omega) hi)
    ((z.side (t := a') le_rfl (by omega) (by omega)).trans (z.inside _ le_rfl (by omega)))

#print axioms Behind
#print axioms collars_of_deep
#print axioms collars
#print axioms common
#print axioms separate
end Approach
#print axioms Frontier.turn
end GNRS.Strip
