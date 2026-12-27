module

public import Proofs.Combinatorics.GNRSChannelRingShores
public import Proofs.Combinatorics.GNRSChannelRingChannel

/-!
# Keeping the two sides of a new channel distinct

Every later rail and every radial interior avoids the horizontal
sides. The first rail touches the lower side. A connected set
through the final rail reaches the upper side, avoiding every
earlier rail and both seams. This set can be just one old column.
-/

@[expose] public section

namespace GNRS.Tiles
open SimpleGraph Set Disc List Flat

variable {V : Type*} {G H P : SimpleGraph V} {S T L R L' R' X Y X' Y' : Set V}
  {q k : ℕ} {x y z : ℕ → V}

/-- The two contacts and the protected vertices of an open row. -/
structure Guard {A : Rails G S L R q x y} (W : A.Window k) (X Y : Set V) : Prop where
  later : ∀ i, 0 < i → i ≤ q → Disjoint (nodes (A.path i)) (X ∪ Y)
  radial : ∀ i < q, ∀ j, Disjoint (nodes (W.mid i j)) (X ∪ Y)
  first : (X ∩ nodes (A.path 0)).Nonempty
  bridge : ∃ E : Set V, E ⊆ S \ (L ∪ R) ∧ (G.induce E).Connected ∧
    (E ∩ nodes (A.path q)).Nonempty ∧ (Y ∩ E).Nonempty ∧
    ∀ i < q, Disjoint E (nodes (A.path i))

/-- The corresponding properties after closing up the two seams. -/
structure Crossing (C : Channel G k q) (S X Y : Set V) : Prop where
  sub : C.band 0 q ⊆ S
  later : ∀ i, 0 < i → i ≤ q → Disjoint (nodes (C.wheel i).rim) (X ∪ Y)
  radial : ∀ i < q, ∀ j, Disjoint (nodes (C.mid i j)) (X ∪ Y)
  first : (X ∩ nodes (C.wheel 0).rim).Nonempty
  bridge : ∃ E : Set V, E ⊆ S ∧ (G.induce E).Connected ∧
    (E ∩ nodes (C.wheel q).rim).Nonempty ∧ (Y ∩ E).Nonempty ∧
    ∀ i < q, Disjoint E (nodes (C.wheel i).rim)

namespace Guard

variable {A : Rails G S L R q x y} {W : A.Window k} (h : Guard W X Y)
  {B : Rails H T L' R' q y z}
  {U V' : Set V}
  (match' : Agree S T (X ∪ Y) (X' ∪ Y'))
  (union : U ∪ V' = (X ∪ Y) ∪ (X' ∪ Y'))
  (lo : X ⊆ U) (hi : Y ⊆ V')
  (clean : ∀ i, 0 < i → i ≤ q → Disjoint (nodes (B.path i)) (X' ∪ Y'))

include h match' union lo hi clean

theorem carry {C : Rails (G ⊔ H) (S ∪ T) L R' q x z} {N : C.Window k}
    (meet : S ∩ T = R)
    (eq : N.mid = W.mid)
    (join : ∀ i ≤ q, nodes (C.path i) = nodes (A.path i) ∪ nodes (B.path i)) :
    Guard N U V' := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i pos hq
    rw [union,join _ hq]
    exact match'.avoid (A.sub _ hq) (B.sub _ hq) (h.later _ pos hq) (clean _ pos hq)
  · intro i hq j
    rw [union,eq]
    exact match'.old_avoid ((W.interior _ hq j).trans Set.sdiff_subset) (h.radial _ hq j)
  · rw [join _ (Nat.zero_le _)]
    exact h.first.mono (inter_subset_inter lo subset_union_left)
  obtain ⟨E,a,b,c,d,m⟩ := h.bridge
  have off : Disjoint E T :=
    Set.disjoint_left.mpr fun _ e t => (a e).2 (.inr (meet.subset ⟨(a e).1,t⟩))
  refine ⟨E,?_,b.mono fun _ _ e => .inl e,?_,d.mono (inter_subset_inter hi (Set.Subset.refl _)),?_⟩
  · intro u t
    exact ⟨.inl (a t).1,fun e => e.elim (fun l => (a t).2 (.inl l))
      fun r => Set.disjoint_left.mp off t (B.right r)⟩
  · rw [join _ le_rfl]
    exact c.mono (inter_subset_inter (Set.Subset.refl _) subset_union_left)
  intro i iq
  rw [join i iq.le,Set.disjoint_union_right]
  exact ⟨m _ iq,off.mono_right (B.sub _ iq.le)⟩

theorem close {C : Channel (G ⊔ H) k q}
    (meet : S ∩ T = R ∪ L)
    (eq : C.mid = W.mid) (inside : C.band 0 q ⊆ S ∪ T)
    (join : ∀ i ≤ q, nodes (C.wheel i).rim = nodes (A.path i) ∪ nodes (B.path i)) :
    Crossing C (S ∪ T) U V' := by
  refine ⟨inside,?_,?_,?_,?_⟩
  · intro i pos hq
    rw [union,join _ hq]
    exact match'.avoid (A.sub _ hq) (B.sub _ hq) (h.later _ pos hq) (clean _ pos hq)
  · intro i hq j
    rw [union,eq]
    exact match'.old_avoid ((W.interior _ hq j).trans Set.sdiff_subset) (h.radial _ hq j)
  · rw [join _ (Nat.zero_le _)]
    exact h.first.mono (inter_subset_inter lo subset_union_left)
  obtain ⟨E,a,b,c,d,m⟩ := h.bridge
  have off : Disjoint E T :=
    Set.disjoint_left.mpr fun _ e t => (a e).2 (meet.subset
      (show _ ∈ S ∩ T from ⟨(a e).1,t⟩)).symm
  refine ⟨E,fun _ t => .inl (a t).1,b.mono fun _ _ e => .inl e,?_,
    d.mono (inter_subset_inter hi (Set.Subset.refl _)),?_⟩
  · rw [join _ le_rfl]
    exact c.mono (inter_subset_inter (Set.Subset.refl _) subset_union_left)
  intro i iq
  rw [join i iq.le,Set.disjoint_union_right]
  exact ⟨m _ iq,off.mono_right (B.sub _ iq.le)⟩
end Guard
end GNRS.Tiles
