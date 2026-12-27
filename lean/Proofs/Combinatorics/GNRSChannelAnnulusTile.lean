import Proofs.Combinatorics.GNRSChannelAnnulusCuts

/-!
# Grouping channel blocks into a bank

Each group uses a contiguous arc of every wheel, and only the
incoming radial path at the selected column. The resulting sets
are connected, are covered by at most two simple paths, and use
only original columns of the designated group.
-/

namespace GNRS.Flat.Parts
open SimpleGraph Disc Set Strip List

variable {V : Type*} {G : SimpleGraph V} {n w i j l r a d t : ℕ} {o : Fin n}
  (Q : Parts o w l r) (C : Channel G n d)

def col (i : ℕ) := spin o (Q.pick i)

def slab (a i t : ℕ) :=
  (C.wheel (a+t)).run o (Q.cut i) (Q.cut (i+1))

def tile (a i t : ℕ) :=
  C.base a (Q.col i) t ∪ nodes (Q.slab C a i t)

theorem take_block (hi : i < w) :
    nodes ((C.wheel (a+t)).block (Q.col i)) ⊆ nodes (Q.slab C a i t) :=
  (C.wheel _).contains o (Q.inside hi).1 (Q.inside hi).2

theorem starts (a t) (hi : i < w) :
    (C.wheel (a+t)).start (Q.col i) ∈ Q.slab C a i t :=
  Q.take_block C hi ((C.wheel _).line _).start

theorem zero (a) (hi : i < w) : Q.tile C a i 0 = nodes (Q.slab C a i 0) := by
  rw [tile,C.begin_row]
  exact union_eq_self_of_subset_left (Q.take_block C (t := 0) hi)

theorem chain (a t) (hi : i < w) : (Q.slab C a i t).IsChain G.Adj :=
  (C.wheel _).run_chain o (Q.bounds hi).2.1.le ((Q.bounds hi).2.2.trans Q.end_le)

theorem neat (a t) (hi : i < w) : (Q.slab C a i t).Nodup :=
  (C.wheel _).run_neat o (Q.bounds hi).2.1.le ((Q.bounds hi).2.2.trans Q.end_le)

theorem tile_conn (hi : i < w) (ht : a+t ≤ d) : (G.induce (Q.tile C a i t)).Connected :=
  induce_union_connected (C.base_conn ht (Q.col i)).preconnected
    (chain_connected (Q.chain C a t hi) (List.ne_nil_of_mem (Q.starts C a t hi))).preconnected
    ⟨_,C.core _ _ _ ((C.wheel _).line _).start,Q.starts C a t hi⟩

/-- Every point lies in an original column of the assigned interval. -/
theorem tile_locate {z} (hi : i < w) (mem : z ∈ Q.tile C a i t) :
    ∃ j, Q.cut i ≤ j ∧ j < Q.cut (i+1) ∧ z ∈ C.base a (spin o j) t := by
  rcases mem with h | h
  · exact ⟨_,(Q.inside hi).1,(Q.inside hi).2,h⟩
  obtain ⟨j,u,v,e⟩ := arc_mem.mp h
  exact ⟨j,u,v,C.core _ _ _ e⟩

theorem tile_across (a t) (hi : i+1 < w) :
    Touch G (Q.tile C a i t) (Q.tile C a (i+1) t) :=
  ((C.wheel (a+t)).adjacent o (Q.bounds (show i < w by omega)).2.1
    (Q.bounds hi).2.1 ((Q.bounds hi).2.2.trans Q.end_le)).mono
    subset_union_right subset_union_right

theorem tile_down (i) (ht : a+t < d) :
    Touch G (Q.tile C a i t) (Q.tile C a i (t+1)) :=
  (C.base_down ht (Q.col i)).mono subset_union_left subset_union_left

/-- A shared vertex forces equal depths and overlapping column
intervals, even when the two interval partitions are different. -/
theorem overlap {l' r' t' : ℕ} (F : Parts o w l' r') {z}
    (hi : i < w) (hj : j < w) (ht : a+t ≤ d) (ht' : a+t' ≤ d)
    (h : z ∈ Q.tile C a i t) (e : z ∈ F.tile C a j t') :
    t = t' ∧ Q.cut i < F.cut (j+1) ∧ F.cut j < Q.cut (i+1) := by
  obtain ⟨u,a₁,a₂,hu⟩ := Q.tile_locate C hi h
  obtain ⟨v,b₁,b₂,hv⟩ := F.tile_locate C hj e
  have same : spin o u = spin o v ∧ t = t' := by
    by_contra! bad
    exact Set.disjoint_left.mp (C.base_dis ht ht' (by grind)) hu hv
  have un := lt_of_lt_of_le a₂ ((Q.bounds hi).2.2.trans Q.end_le)
  have vn := lt_of_lt_of_le b₂ ((F.bounds hj).2.2.trans F.end_le)
  have := spin_inj o un vn same.1
  omega

theorem tile_dis {t'} (hi : i < w) (hj : j < w) (ht : a+t ≤ d) (ht' : a+t' ≤ d)
    (ne : i ≠ j ∨ t ≠ t') :
    Disjoint (Q.tile C a i t) (Q.tile C a j t') := by
  apply Set.disjoint_left.mpr
  intro z h e
  have same := Q.overlap C Q hi hj ht ht' h e
  rcases lt_trichotomy i j with lt | eq | gt
  · have := Q.mono (show i+1 ≤ j from lt) hj.le
    omega
  · omega
  have := Q.mono (show j+1 ≤ i from gt) hi.le
  omega

/-- Two covering paths suffice. One is the whole rim interval,
the other the incoming radial path with its last vertex. -/
theorem tile_cover (hi : i < w) (ht : a+t ≤ d) :
    ∃ L : Fin 4 → List V,
      (∀ k, (L k).IsChain G.Adj ∧ (L k).Nodup ∧ nodes (L k) ⊆ Q.tile C a i t) ∧
      ∀ z ∈ Q.tile C a i t, ∃ k, z ∈ L k := by
  cases t with
  | zero =>
    rw [Q.zero C a hi]
    exact ⟨fun _ => Q.slab C a i 0,fun _ => ⟨Q.chain C _ _ hi,Q.neat C _ _ hi,Subset.rfl⟩,
      fun _ h => ⟨0,h⟩⟩
  | succ t =>
    let P := C.mid (a+t) (Q.col i) ++ [C.stop (a+t) (Q.col i)]
    let L (k : Fin 4) := if k.val = 0 then P else Q.slab C a i (t+1)
    have h : a+t < d := by omega
    have sub : nodes P ⊆ C.base a (Q.col i) (t+1) := by
      rw [C.next_row]
      intro z hz
      rcases List.mem_append.mp hz with m | m
      · exact .inr m
      rw [List.mem_singleton.mp m]
      exact .inl (C.last _ h _)
    refine ⟨L,?_,?_⟩
    · intro k
      unfold L
      split
      · exact ⟨(C.tail h _).1,(C.tail h _).2.1,sub.trans subset_union_left⟩
      exact ⟨Q.chain C _ _ hi,Q.neat C _ _ hi,subset_union_right⟩
    rintro z (mem | mem)
    · rw [C.next_row] at mem
      rcases mem with block | interior
      · exact ⟨1,Q.take_block C (a := a) (t := t+1) hi block⟩
      exact ⟨0,List.mem_append.mpr (.inl interior)⟩
    exact ⟨1,mem⟩

#print axioms tile_conn
#print axioms tile_across
#print axioms tile_down
#print axioms tile_dis
#print axioms tile_cover

end GNRS.Flat.Parts
