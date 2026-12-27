module

public import Proofs.Combinatorics.GNRSFlatCrossings

/-!
# Chaining individual switches

One crossing in each of many disjoint windows gives the linked grid
required for the clique router. Within one window, a and c are the
left endpoints on the upper and lower side respectively, and b and d
are the right endpoints. The two connected sets run a to d and b to c.
-/

@[expose] public section

namespace GNRS.Flat.Mesh
open SimpleGraph Disc

variable {V : Type*} {G : SimpleGraph V} {w h p q : ℕ} {M : Mesh G w h}

/-- Common horizontal bands used for all switches. -/
structure Frame (w h p : ℕ) where
  l : ℕ
  r : ℕ
  t : ℕ
  b : ℕ
  width : r < w
  room : 2*p ≤ t
  gap : t < b
  height : b+2*p < h

variable {F : Frame w h p}

/-- A switch uses two connected arms outside the two horizontal bands. -/
structure Switch (M : Mesh G w h) (F : Frame w h p) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  upper : F.l ≤ a ∧ a < b ∧ b ≤ F.r
  lower : F.l ≤ c ∧ c < d ∧ d ≤ F.r
  one : Set V
  two : Set V
  conn1 : (G.induce one).Connected
  conn2 : (G.induce two).Connected
  dis : Disjoint one two
  ta : Touch G (M.cell a F.t) one
  tb : Touch G (M.cell b F.t) two
  tc : Touch G two (M.cell c F.b)
  td : Touch G one (M.cell d F.b)
  freeTop : Disjoint (one ∪ two) (M.rect F.l F.r (F.t-2*p) F.t)
  freeBot : Disjoint (one ∪ two) (M.rect F.l F.r F.b (F.b+2*p))

namespace Switch

variable (S : Fin q → Switch M F)

/-- The support is used to check independence between switches. -/
def region (A : Switch M F) := A.one ∪ A.two

/-- Convert a list of switches in their horizontal order to the
two lists of endpoints for the grid router. -/
def assemble (top : ∀ i j, i < j → (S i).b < (S j).a)
    (bottom : ∀ i j, i < j → (S i).d < (S j).c)
    (indep : ∀ i j, i ≠ j → Disjoint (S i).region (S j).region) : Crossings M p q where
  l := F.l
  r := F.r
  t := F.t
  b := F.b
  width := F.width
  room := F.room
  gap := F.gap
  height := F.height
  upper := Rail.pair _ _ (fun i => (S i).upper) top
  lower := Rail.pair _ _ (fun i => (S i).lower) bottom
  arm := weave ∅ (fun i => (S i).one) (fun i => (S i).two)
  conn i hi := by
    obtain ⟨t,h,rfl | rfl⟩ := pair_index hi
    · rw [weave_even _ _ _ h]
      exact (S _).conn1
    rw [weave_odd _ _ _ h]
    exact (S _).conn2
  dis i j hi hj ne := by
    obtain ⟨u,hu,one⟩ := pair_index hi
    obtain ⟨v,hv,two⟩ := pair_index hj
    by_cases eq : u = v
    · subst v
      rcases one with rfl | rfl <;> rcases two with rfl | rfl
      · exact (ne rfl).elim
      · rw [weave_even _ _ _ hu,weave_odd _ _ _ hu]
        exact (S _).dis
      · rw [weave_even _ _ _ hu,weave_odd _ _ _ hu]
        exact (S _).dis.symm
      exact (ne rfl).elim
    have dis := indep ⟨u,hu⟩ ⟨v,hv⟩ (fun e => eq (congrArg Fin.val e))
    rcases one with rfl | rfl <;> rcases two with rfl | rfl <;>
      simp only [weave_even _ _ _ hu,weave_odd _ _ _ hu,weave_even _ _ _ hv,
        weave_odd _ _ _ hv]
    · exact dis.mono Set.subset_union_left Set.subset_union_left
    · exact dis.mono Set.subset_union_left Set.subset_union_right
    · exact dis.mono Set.subset_union_right Set.subset_union_left
    exact dis.mono Set.subset_union_right Set.subset_union_right
  freeTop i hi := by
    obtain ⟨t,h,rfl | rfl⟩ := pair_index hi
    · rw [weave_even _ _ _ h]
      exact (S _).freeTop.mono_left Set.subset_union_left
    rw [weave_odd _ _ _ h]
    exact (S _).freeTop.mono_left Set.subset_union_right
  freeBot i hi := by
    obtain ⟨t,h,rfl | rfl⟩ := pair_index hi
    · rw [weave_even _ _ _ h]
      exact (S _).freeBot.mono_left Set.subset_union_left
    rw [weave_odd _ _ _ h]
    exact (S _).freeBot.mono_left Set.subset_union_right
  start i hi := by
    obtain ⟨t,h,rfl | rfl⟩ := pair_index hi
    · simp only [Rail.pair,weave_even _ _ _ h]
      exact (S _).ta
    simp only [Rail.pair,weave_odd _ _ _ h]
    exact (S _).tb
  down i hi := by
    simp only [Rail.pair,weave_even _ _ _ hi,weave_odd _ _ _ hi]
    exact (S _).td
  up i hi := by
    simp only [Rail.pair,weave_even _ _ _ hi,weave_odd _ _ _ hi]
    exact (S _).tc

end Switch
end GNRS.Flat.Mesh
