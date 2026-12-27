import Proofs.Combinatorics.GNRSDiscOrder

/-!
# A rooted tripod would force a cross

We follow the tripod step in Robertson and Seymour, Graph Minors IX
(also the appendix to Kawarabayashi, Thomas and Wollan, arXiv:1207.6927).
Using branch sets instead of parametrized paths makes the augmenting
argument a finite maximization. This file deals with the terminal case
where a center has already reached the rim.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S R A B : Set V} {x y : V} {L : List V}
  {C : Fin 3 → Set V}

/-- Partition a connected set between two distinct specified vertices.
The component of y after deleting x is one part. All other components
are joined through x. -/
lemma divide (c : (G.induce S).Connected) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    ∃ A B, A ∪ B = S ∧ Disjoint A B ∧ (G.induce A).Connected ∧
      (G.induce B).Connected ∧ x ∈ A ∧ y ∈ B ∧ Touch G A B := by
  let B := part G (S \ {x}) y
  have ny : y ∈ S \ {x} := ⟨hy, ne.symm⟩
  have sub : B ⊆ S \ {x} := part_sub G _ _
  have ax : x ∈ S \ B := ⟨hx, fun h => (sub h).2 rfl⟩
  have left : (G.induce (S \ B)).Connected := by
    apply Via.gather ax
    intro z hz
    have reach : z ∈ B ∨ Via G (S \ B) x z := by
      apply propagate c hx (.inr (Via.refl G ax)) _ hz.1
      intro u _ v hv e h
      by_cases vb : v ∈ B
      · exact .inl vb
      right
      rcases h with h | h
      · have eq : v = x := by_contra fun bad => vb (part_closed h ⟨hv,bad⟩ e)
        subst v
        exact Via.refl G ax
      exact h.step ⟨hv, vb⟩ e
    exact reach.resolve_left hz.2
  obtain ⟨u, hu, v, ⟨_, eq⟩, e⟩ := part_exit c ny ⟨x,hx,rfl⟩
  have cover : S \ B ∪ B = S := sdiff_union_of_subset (sub.trans sdiff_subset)
  exact ⟨_, _, cover, Set.disjoint_sdiff_left, left, part_connected G ny, ax,
    mem_part G ny, x, ax, u, hu, (show v = x from eq) ▸ e.symm⟩

/-- Two centers and three pairwise disjoint terminal arms. -/
structure Tripod (G : SimpleGraph V) (S R A B : Set V) (C : Fin 3 → Set V) : Prop where
  left : A ⊆ S
  right : B ⊆ S
  ca : (G.induce A).Connected
  cb : (G.induce B).Connected
  apart : Disjoint A B
  arms : ∀ i, C i ⊆ S
  conn : ∀ i, (G.induce (C i)).Connected
  separate : ∀ i j, i ≠ j → Disjoint (C i) (C j)
  da : ∀ i, Disjoint A (C i)
  db : ∀ i, Disjoint B (C i)
  ta : ∀ i, Touch G A (C i)
  tb : ∀ i, Touch G B (C i)
  rim : ∀ i, (C i ∩ R).Nonempty

namespace Tripod

lemma flip (p : Tripod G S R A B C) : Tripod G S R B A C :=
  ⟨p.right, p.left, p.cb, p.ca, p.apart.symm, p.arms, p.conn, p.separate, p.db, p.da,
    p.tb, p.ta, p.rim⟩

/-- One arm routes to the first center while the other two are joined
through the second. -/
lemma pair (p : Tripod G S R A B C) {t : Fin 3 → V} (inside : ∀ i, t i ∈ C i)
    (hx : x ∈ A) {i j k : Fin 3} (ij : i ≠ j) (jk : j ≠ k) :
    Pair G S x (t i) (t j) (t k) := by
  have e : Touch G (B ∪ C i) (C k) := (p.tb k).mono subset_union_left Subset.rfl
  have h := e.join ((p.tb i).join p.cb (p.conn i)) (p.conn k)
  refine ⟨A ∪ C j, B ∪ C i ∪ C k, union_subset p.left (p.arms _),
    union_subset (union_subset p.right (p.arms _)) (p.arms _),
    (p.ta j).join p.ca (p.conn j), h, ?_, .inl hx, .inr (inside _),
    .inl (.inr (inside _)), .inr (inside _)⟩
  rw [Set.disjoint_union_left]
  simp only [Set.disjoint_union_right]
  exact ⟨⟨⟨p.apart, p.da i⟩, p.da k⟩,
    ⟨⟨(p.db j).symm, p.separate _ _ ij.symm⟩, p.separate _ _ jk⟩⟩

lemma off (p : Tripod G S (nodes L) A B C) (clear : Clear G S L) (nd : L.Nodup) :
    Disjoint A (nodes L) := by
  rw [Set.disjoint_left]
  intro x hx rx
  obtain ⟨l,r,rfl⟩ := List.append_of_mem (mem_nodes.mp rx)
  have head : Clear G S (x :: (r ++ l)) := clear.rotate
  have clean : (x :: (r ++ l)).Nodup := List.nodup_append_comm.mp nd
  choose t arm rim using p.rim
  have sub : Set.range t ⊆ nodes (r ++ l) := by
    rintro _ ⟨i,rfl⟩
    rcases List.mem_append.mp (mem_nodes.mp (rim i)) with h | h
    · exact List.mem_append.mpr (.inr h)
    have ne : t i ≠ x := fun e => Set.disjoint_left.mp (p.da i) hx (e ▸ arm i)
    exact List.mem_append.mpr (.inl ((List.mem_cons.mp h).resolve_left ne))
  have inj : Function.Injective t := by
    intro i j e
    exact by_contra fun ne => Set.disjoint_left.mp (p.separate i j ne) (arm i) (e ▸ arm j)
  have count : 2 < (Set.range t).ncard := by
    rw [Set.ncard_range_of_injective inj]
    simp
  obtain ⟨_,_,_,o,⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ := ordered_three sub count
  have distinct := (List.nodup_cons.mp clean).2.sublist o
  simp only [List.nodup_cons, List.mem_cons, not_or] at distinct
  exact head (o.cons_cons x) (p.pair arm hx (fun e => distinct.1.1 (congrArg t e))
    (fun e => distinct.2.1.1 (congrArg t e)))

end Tripod

#print axioms divide
#print axioms Tripod.flip
#print axioms Tripod.pair
#print axioms Tripod.off
end GNRS.Disc
