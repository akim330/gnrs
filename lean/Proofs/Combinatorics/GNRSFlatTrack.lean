module

public import Proofs.Combinatorics.GNRSFlatTarget
public import Proofs.Combinatorics.GNRSDiscPath

/-!
# Transferring the large side to a smaller grid

Each new column is anchored to a distinct original column. For a
small separator, choose a surviving new row, a surviving new column
and a surviving original anchor column independently. The latter
meets an original row known to lie on the required side. Connectivity
then puts the whole surviving new cross on that side as well.
-/

@[expose] public section

namespace GNRS.Flat
open SimpleGraph Disc Grid Set

variable {V : Type*} {G : SimpleGraph V} {m n r R : ℕ} {A B X : Set V}

private theorem misses [Finite V] (M : Model G m) (S : Set V) (small : S.ncard < n)
    (f : Fin n → Fin m → Fin m × Fin m)
    (dis : ∀ i j, i ≠ j → ∀ k l, f i k ≠ f j l) :
    ∃ i, ∀ k, Disjoint (M.branch (f i k)) S := by
  by_contra! bad
  have hit (i) : ∃ k, ∃ x ∈ M.branch (f i k), x ∈ S := by
    obtain ⟨k,h⟩ := bad i
    exact ⟨k,Set.not_disjoint_iff.mp h⟩
  choose k x mem inside using hit
  let g (i : Fin n) : S := ⟨x i,inside i⟩
  have inj : Function.Injective g := by
    intro i j eq
    have same : x i = x j := congrArg Subtype.val eq
    by_contra ne
    exact Set.disjoint_left.mp (M.disjoint _ _ (dis i j ne _ _)) (mem i) (same.symm ▸ mem j)
  have count := Nat.card_le_card_of_injective g inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at count
  exact small.not_ge count

/-- A step that avoids the separator cannot change open sides. -/
private theorem stay (sep : Separation G A B) {x y : V}
    (side : x ∈ B \ A) (edge : G.Adj x y) (safe : y ∉ A ∩ B) : y ∈ B \ A := by
  have cover : y ∈ A ∪ B := sep.cover.symm ▸ mem_univ y
  have out : y ∉ A := fun h => sep.apart y ⟨h,fun k => safe ⟨h,k⟩⟩ x side edge.symm
  exact ⟨cover.resolve_left out,out⟩

/-- Propagate the side along a row or column using the path graph. -/
private theorem follow (M : Model G m) (sep : Separation G A B)
    (f : Fin m → Fin m × Fin m) (step : ∀ i j, (pathGraph m).Adj i j →
      (square m).Adj (f i) (f j)) (free : ∀ i, Disjoint (M.branch (f i)) (A ∩ B))
    {s : Fin m} {x : V} (start : x ∈ M.branch (f s)) (side : x ∈ B \ A) :
    ∀ i, M.branch (f i) ⊆ B \ A := by
  have fill (i) {y} (mem : y ∈ M.branch (f i)) (hy : y ∈ B \ A) :
      M.branch (f i) ⊆ B \ A := by
    intro z hz
    exact propagate (P := fun u => u ∈ B \ A) (M.connected _) mem hy
      (fun _ _ _ h e h' => stay sep h' e (Set.disjoint_left.mp (free i) h)) hz
  intro i
  obtain ⟨path⟩ := preconnected_pathGraph m s i
  induction path generalizing x with
  | nil => exact fill _ start side
  | cons e _ ih =>
    obtain ⟨u,hu,v,hv,d⟩ := M.edge _ _ (step _ _ e)
    exact ih hv (stay sep (fill _ start side hu) d (Set.disjoint_left.mp (free _) hv))

/-- Anchoring requires an intersection of branch sets, allowing the
new branches to extend beyond the original grid. -/
theorem track [Finite V] (M : Model G m) (N : Model G n)
    (old : M.Tracks X R) (room : r ≤ R) (size : r ≤ n)
    (col : Fin n → Fin m) (inj : Function.Injective col)
    (anchor : ∀ i j, ∃ t, (N.branch (i,j) ∩ M.branch (col j,t)).Nonempty) :
    Flat.Tracks G N X r := by
  intro A B sep small right
  obtain ⟨_,t,_,row⟩ := old A B sep (lt_of_lt_of_le small room) right
  have few := lt_of_lt_of_le small size
  obtain ⟨j,safe⟩ := misses M (A ∩ B) few (fun j k => (col j,k))
    (fun i j ne _ _ eq => ne (inj (congrArg Prod.fst eq)))
  obtain ⟨x,hx⟩ := Disc.inhabited (M.connected (col j,t))
  have chosen := follow M sep (fun k => (col j,k)) (fun _ _ h => boxProd_adj_right.mpr h)
    safe (s := t) hx (row _ hx)
  obtain ⟨i,across⟩ := misses N (A ∩ B) few (fun i k => (i,k))
    (fun _ _ ne _ _ eq => ne (congrArg Prod.fst eq))
  obtain ⟨k,z,hz,kz⟩ := anchor i j
  have good := follow N sep (fun u => (i,u)) (fun _ _ h => boxProd_adj_right.mpr h)
    across (s := j) hz (chosen _ kz)
  obtain ⟨l,down⟩ := misses N (A ∩ B) few (fun j k => (k,j))
    (fun _ _ ne _ _ eq => ne (congrArg Prod.snd eq))
  obtain ⟨v,hv⟩ := Disc.inhabited (N.connected (i,l))
  exact ⟨i,l,good,follow N sep (fun u => (u,l)) (fun _ _ h => boxProd_adj_left.mpr h)
    down (s := i) hv (good _ hv)⟩

end GNRS.Flat
