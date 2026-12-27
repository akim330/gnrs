import Proofs.Combinatorics.GNRSGridBramblePath

/-!
# Splitting a path into high-order pieces

The order of the subfamily meeting a path increases by at most one
when a vertex is added. Remove a shortest suffix attaining the desired
order. Covering that suffix costs exactly the desired order, so the
remainder still has enough order for all the other pieces.
-/

namespace GNRS.Grid.Bramble
open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V}
variable {F : Set (Set V)} {P Q D : Set V} {k r : ℕ}

/-- `D` meets every member of `F` that meets `P`. -/
def Covers (F : Set (Set V)) (P D : Set V) : Prop :=
  ∀ S ∈ F, (P ∩ S).Nonempty → (D ∩ S).Nonempty

/-- The subfamily meeting `P` has hitting number at least `k`. -/
def OrderAtLeast (F : Set (Set V)) (P : Set V) (k : ℕ) : Prop :=
  ∀ D, Covers F P D → k ≤ D.ncard

/-- If the order bound fails, adding one vertex costs at most one
extra vertex in a cover. -/
private lemma cover_insert (h : ¬ OrderAtLeast F P k) (x : V) :
    ∃ D, Covers F (insert x P) D ∧ D.ncard ≤ k := by
  unfold OrderAtLeast at h
  push Not at h
  obtain ⟨D, hd, hdk⟩ := h
  refine ⟨insert x D, ?_, (Set.ncard_insert_le x D).trans hdk⟩
  rintro S hS ⟨z, hz, hzS⟩
  rcases hz with rfl | hz
  · exact ⟨z, Set.mem_insert _ _, hzS⟩
  · obtain ⟨w, hw, hwS⟩ := hd S hS ⟨z, hz, hzS⟩
    exact ⟨w, Set.mem_insert_of_mem x hw, hwS⟩

/-- After discarding a piece covered at cost `k`, the order of the rest
has dropped by at most `k`. -/
private lemma order_sdiff (h : OrderAtLeast F P (r + k)) (hQ : Covers F Q D)
    (hD : D.ncard ≤ k) : OrderAtLeast F (P \ Q) r := by
  intro E hE
  have hu : Covers F P (E ∪ D) := by
    rintro S hS ⟨x, hx, hxS⟩
    by_cases hxQ : x ∈ Q
    · obtain ⟨z, hz, hzS⟩ := hQ S hS ⟨x, hxQ, hxS⟩
      exact ⟨z, Or.inr hz, hzS⟩
    · obtain ⟨z, hz, hzS⟩ := hE S hS ⟨x, ⟨hx, hxQ⟩, hxS⟩
      exact ⟨z, Or.inl hz, hzS⟩
  have := (h _ hu).trans (Set.ncard_union_le _ _)
  omega

/-- A prefix of a path may be empty. Otherwise we keep its starting
vertex so that a preceding edge can be added during induction. -/
private def Starts (G : SimpleGraph V) (x : V) (P : Set V) : Prop :=
  P = ∅ ∨ ∃ y, ∃ p : G.Walk x y, p.IsPath ∧ P = vertices p

private lemma prepend (e : G.Adj x y) (hp : Starts G y P) (hx : x ∉ P) :
    Starts G x (insert x P) := by
  right
  rcases hp with rfl | ⟨z, p, hp, rfl⟩
  · exact ⟨x, .nil, .nil, by simp⟩
  · exact ⟨z, .cons e p, (Walk.cons_isPath_iff _ _).mpr ⟨hp, hx⟩, by simp⟩

/-- Peel a suffix of exact order `k`. Test the tail first. When it does
not suffice, the whole path has order exactly `k` by `cover_insert`. -/
private lemma peel (hk : 0 < k) (p : G.Walk x y) (hp : p.IsPath)
    (h : OrderAtLeast F (vertices p) k) :
    ∃ Q ⊆ vertices p, PathSet G Q ∧ OrderAtLeast F Q k ∧
      (∃ D, Covers F Q D ∧ D.ncard ≤ k) ∧ Starts G x (vertices p \ Q) := by
  induction p with
  | @nil x =>
    refine ⟨_, Set.Subset.rfl, ⟨x, x, .nil, hp, rfl⟩, h, ?_, Or.inl (by simp)⟩
    exact ⟨_, fun _ _ ht ↦ ht, by simpa using Nat.succ_le_of_lt hk⟩
  | @cons x a y e p ih =>
    obtain ⟨hp', hx⟩ := (Walk.cons_isPath_iff e p).mp hp
    by_cases ht : OrderAtLeast F (vertices p) k
    · obtain ⟨Q, hQ, hpath, hord, hcov, hstart⟩ := ih hp' ht
      rw [vertices_cons]
      refine ⟨Q, hQ.trans (Set.subset_insert _ _), hpath, hord, hcov, ?_⟩
      have hnot : x ∉ Q := fun h ↦ hx (hQ h)
      have he : insert x (vertices p) \ Q = insert x (vertices p \ Q) := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_insert_iff]
        by_cases hz : z = x
        · simp [hz, hnot]
        · simp [hz]
      rw [he]
      exact prepend e hstart (fun h ↦ hx h.1)
    · refine ⟨_, Set.Subset.rfl, ⟨x, y, .cons e p, hp, rfl⟩, h, ?_, Or.inl (by simp)⟩
      rw [vertices_cons]
      exact cover_insert ht x

/-- A positive order excludes the empty remainder. -/
private lemma path_of_positive (hp : P = ∅ ∨ PathSet G P) (h : OrderAtLeast F P k)
    (hk : 0 < k) : PathSet G P := by
  rcases hp with rfl | hp
  · have := h ∅ fun _ _ ht ↦ ht
    rw [Set.ncard_empty] at this
    omega
  · exact hp

/-- Repeated suffix removal yields disjoint paths. The input is allowed
to be empty for the final step `r = 0`. -/
lemma split (hk : 0 < k) (hp : P = ∅ ∨ PathSet G P) (h : OrderAtLeast F P (r * k)) :
    ∃ Q : Fin r → Set V, (∀ i, Q i ⊆ P ∧ PathSet G (Q i) ∧ OrderAtLeast F (Q i) k) ∧
      ∀ i j, i ≠ j → Disjoint (Q i) (Q j) := by
  induction r generalizing P with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ r ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨x, y, p, hpath, rfl⟩ := path_of_positive hp h (by omega)
    change OrderAtLeast F (vertices p) (r * k + k) at h
    have h' : OrderAtLeast F (vertices p) k := fun D hd ↦
      (Nat.le_add_left _ _).trans (h D hd)
    obtain ⟨Q, hQ, hpathQ, hordQ, ⟨D, hcov, hD⟩, hstart⟩ := peel hk p hpath h'
    have hrest : vertices p \ Q = ∅ ∨ PathSet G (vertices p \ Q) := by
      rcases hstart with he | ⟨z, q, hq, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨x, z, q, hq, he⟩
    obtain ⟨R, hR, hd⟩ := ih hrest (order_sdiff h hcov hD)
    have hdis (i : Fin r) : Disjoint (R i) Q :=
      Set.disjoint_left.mpr fun _ hz ↦ ((hR i).1 hz).2
    refine ⟨Fin.cons Q R, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact ⟨hQ, hpathQ, hordQ⟩
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨fun _ hz ↦ ((hR i).1 hz).1, (hR i).2⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · rw [Fin.cons_zero, Fin.cons_succ]
        exact (hdis _).symm
      · rw [Fin.cons_zero, Fin.cons_succ]
        exact hdis _
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact hd _ _ fun h ↦ hij (congrArg Fin.succ h)

#print axioms Covers
#print axioms OrderAtLeast
#print axioms cover_insert
#print axioms order_sdiff
#print axioms Starts
#print axioms prepend
#print axioms peel
#print axioms path_of_positive
#print axioms split

end GNRS.Grid.Bramble
