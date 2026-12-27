import Proofs.Combinatorics.GNRSFlatLinks

/-!
# Pairing along an ordered coordinate

For strictly monotone or antitone remote coordinates, the intervals
spanned by successive pairs do not overlap. This argument works along
rows and columns as well as along one simple path in a single cell.
-/

namespace GNRS.Flat.Mesh
open SimpleGraph Disc

variable {V α : Type*} {G : SimpleGraph V} {w h p a b q : ℕ} {M : Mesh G w h}
  {J : Jumps M p a b α} {S : Finset α} {U : Set V}

/-- Join remote ends by taking a strip for each pair of consecutive
coordinates, allowing the orientation to be reversed. -/
theorem pair_strips {s t : ℕ} (f : Fin (2*q) → α) (mem : ∀ i, f i ∈ S)
    (inc : StrictMono (J.x ∘ f)) (z : Fin (2*q) → ℕ)
    (order : StrictMono z ∨ StrictAnti z) (bounds : ∀ i, s ≤ z i ∧ z i ≤ t)
    (strip : ℕ → ℕ → Set V)
    (sub : ∀ l r, s ≤ l → r ≤ t → strip l r ⊆ U)
    (conn : ∀ l r, s ≤ l → l ≤ r → r ≤ t → (G.induce (strip l r)).Connected)
    (inside : ∀ i l r, l ≤ z i → z i ≤ r → J.tail (f i) ∈ strip l r)
    (sep : ∀ l r l' r', r ≤ t → r' ≤ t → r < l' ∨ r' < l →
      Disjoint (strip l r) (strip l' r')) : Nonempty (Links J S U q) := by
  let L (i : Fin q) := min (z (evenSlot i)) (z (oddSlot i))
  let R (i : Fin q) := max (z (evenSlot i)) (z (oddSlot i))
  have lo (i) : s ≤ L i := le_min (bounds _).1 (bounds _).1
  have hi (i) : R i ≤ t := max_le (bounds _).2 (bounds _).2
  have lr (i) : L i ≤ R i := (min_le_left _ _).trans (le_max_left _ _)
  have sorted (i j : Fin q) (lt : i < j) : Disjoint (strip (L i) (R i)) (strip (L j) (R j)) := by
    apply sep _ _ _ _ (hi i) (hi j)
    unfold L R
    rcases order with mono | anti
    · have := mono (in_pair i)
      have := mono (between_pairs lt)
      have := mono (in_pair j)
      omega
    have := anti (in_pair i)
    have := anti (between_pairs lt)
    have := anti (in_pair j)
    omega
  refine ⟨⟨f,mem,inc,fun i => strip (L i) (R i),fun i => sub _ _ (lo i) (hi i),
    fun i => conn _ _ (lo i) (lr i) (hi i),
    fun _ => inside _ _ _ (min_le_left _ _) (le_max_left _ _),
    fun _ => inside _ _ _ (min_le_right _ _) (le_max_right _ _),?_⟩⟩
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim (sorted i j) (fun ji => (sorted j i ji).symm)

/-- The closed segment of a simple path between indices l and r. -/
def piece (L : List V) (l r : ℕ) :=
  {v | ∃ i, ∃ hi : i < L.length, l ≤ i ∧ i ≤ r ∧ L[i] = v}

private theorem piece_conn {L : List V} (line : L.IsChain G.Adj) {l r}
    (lr : l ≤ r) (bound : r < L.length) : (G.induce (piece L l r)).Connected := by
  have start : l < L.length := by omega
  have hit (i) (li : l ≤ i) (ir : i ≤ r) :
      L[i]'(by omega) ∈ piece L l r := ⟨i,by omega,li,ir,rfl⟩
  have walk (i : ℕ) (li : l ≤ i) (ir : i ≤ r) :
      Via G (piece L l r) L[l] (L[i]'(by omega)) := by
    induction i, li using Nat.le_induction with
    | base => exact Via.refl _ (hit l le_rfl lr)
    | succ i li ih =>
      exact (ih (by omega)).step (hit _ (by omega) ir)
        (List.isChain_iff_getElem.mp line i (by omega))
  apply Via.gather (hit l le_rfl lr)
  rintro v ⟨i,hi,li,ir,rfl⟩
  exact walk i li ir

/-- Consecutive pairs on one simple path can be joined without
interference from the other pairs. -/
theorem pair_line (pos : 0 < q) (f : Fin (2*q) → α) (mem : ∀ i, f i ∈ S)
    (inc : StrictMono (J.x ∘ f)) (z : Fin (2*q) → ℕ)
    (order : StrictMono z ∨ StrictAnti z) (L : List V)
    (line : L.IsChain G.Adj) (simple : L.Nodup) (sub : nodes L ⊆ U)
    (bounds : ∀ i, z i < L.length) (hits : ∀ i, L[z i]'(bounds i) = J.tail (f i)) :
    Nonempty (Links J S U q) := by
  apply pair_strips (s := 0) (t := L.length-1) f mem inc z order
    (fun i => ⟨Nat.zero_le _,by have := bounds i; omega⟩) (piece L)
  · rintro l r _ _ v ⟨i,hi,_,_,rfl⟩
    exact sub (List.getElem_mem hi)
  · intro l r _ lr hi
    let i : Fin (2*q) := ⟨0,by omega⟩
    have := bounds i
    exact piece_conn line lr (by omega)
  · exact fun i _ _ lo hi => ⟨z i,bounds i,lo,hi,hits i⟩
  intro l r l' r' _ _ sep
  apply Set.disjoint_left.mpr
  rintro v ⟨i,hi,li,ir,rfl⟩ ⟨j,hj,lj,jr,eq⟩
  have := simple.getElem_inj_iff.mp eq
  omega

#print axioms pair_strips
#print axioms pair_line

end GNRS.Flat.Mesh
