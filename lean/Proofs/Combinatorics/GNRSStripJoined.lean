import Proofs.Combinatorics.GNRSStripAttach

/-!
# The common interface for single and double wheels

Each bank contributes its private horizontal arcs and uses a
return row beyond the local levels of the other bank. No
additional topological assumption is made on the region joining
the two banks.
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


/-- The two approaches to the same marked belt. -/
structure Joined (s : Survey U S K a c) (z : Survey T S J a' c') (m : Marks M R)
    (o : Fin n) (b : Fin n') (f : Fin w → Fin n) (g : Fin w → Fin n') (rev : Bool) : Prop where
  upper : ∃ A, Approach s m true o f false A
  lower : ∃ B, Approach z m false b g rev B
  first : Approach.Behind s (nodes (T.wheel (c'-7)).rim)
  second : Approach.Behind z (nodes (U.wheel (c-7)).rim)
  apart : ∀ i j l r, Disjoint (hold U a c o (f i) (f j)) (hold T a' c' b (g l) (g r))

namespace Joined

variable (j : Joined s z m o b f g rev)
include j

lemma reserved (W : Blocks w q) {i l : Fin q} (ne : i ≠ l) :
    Disjoint (heldPart U a c o f W i ∪ heldPart T a' c' b g W i)
      (heldPart U a c o f W l ∪ heldPart T a' c' b g W l) := by
  obtain ⟨_,up⟩ := j.upper
  obtain ⟨_,down⟩ := j.lower
  exact Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_right.mpr ⟨up.disjoint W ne,j.apart _ _ _ _⟩,
     Set.disjoint_union_right.mpr ⟨(j.apart _ _ _ _).symm,down.disjoint W ne⟩⟩

theorem collars (quiet : M.Quiet W Z i) (first : 0 < W.base i)
    (wide : 6 ≤ W.count i)
    (clean : Disjoint (heldPart U a c o f W i ∪ heldPart T a' c' b g W i) Z) :
    Nonempty (m.Collars W i Z) := by
  obtain ⟨_,up⟩ := j.upper
  obtain ⟨_,down⟩ := j.lower
  exact up.collars down quiet first wide clean j.first j.second

#print axioms reserved
#print axioms collars
end Joined

/-- On one wheel the two sectors have disjoint angular intervals.
The complementary order is obtained by rotating the wheel once. -/
theorem Joined.one {g : Fin w → Fin n} {B : Fin w → Set V}
    {m : Marks M (nodes (U.wheel c).rim)} (s : Survey U S K a c)
    (up : StrictMono (Bend.clock o ∘ f)) (down : Channel.Sorted o g rev)
    (before : ∀ i j, Bend.clock o (f i) < Bend.clock o (g j))
    (first : U.Assigned c f false (m.pin true) (m.block true))
    (second : U.Assigned c g rev (m.pin false) (m.block false))
    (bars : ∀ i : Fin w, Channel.Trace G (U.band a (c-a)) (B i)
      (U.stop (a-1) (f i)) (U.stop (a-1) (g i))
      (U.leg a c (f i)) (U.leg a c (g i)) (m.bar i.val))
    (rot : (U.wheel c).rim ~r (arc (m.block true) 0 w ++
      Channel.read rev (arc (m.block false) 0 w))) :
    Joined s s m o o f g rev := by
  have h (i) := Approach.trace_on (bars i)
  refine ⟨?_,?_,Approach.common s,Approach.common s,
    fun i j l r => hold_dis s.size (spread_dis before i j l r)⟩
  · apply Approach.attach s m true (show Channel.Sorted o f false from up) first rot
      _ (fun i => (h i).1) inter_subset_right
    · intro t lo hi l r i x m
      have z := (h i).2.2 ⟨m.2,Approach.sector_band lo hi _ _ m.1⟩
      have out : g i ∉ spread o (f l) (f r) :=
        Set.disjoint_right.mp (spread_dis before l r i i) (by simp [spread])
      exact z.resolve_right (Set.disjoint_left.mp (Approach.sector_off s lo hi out) m.1)
    rw [Channel.nodes_read]
    exact inter_subset_left
  apply Approach.attach s m false down second (rot.trans (List.isRotated_append ..))
    inter_subset_left (fun i => (h i).2.1) inter_subset_right
  intro t lo hi l r i x m
  have z := (h i).2.2 ⟨m.2,Approach.sector_band lo hi _ _ m.1⟩
  have out : f i ∉ spread o (g l) (g r) :=
    Set.disjoint_left.mp (spread_dis before i i l r) (by simp [spread])
  exact z.resolve_left (Set.disjoint_left.mp (Approach.sector_off s lo hi out) m.1)

#print axioms Joined
#print axioms Joined.one
end GNRS.Strip
