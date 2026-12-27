module

public import Proofs.Combinatorics.GNRSChannelRingSector
public import Proofs.Combinatorics.GNRSChannelRingChannel
public import Proofs.Combinatorics.GNRSTilesDisk

/-!
# Rails through a sector tile of the old channel

The retained sector consists of consecutive old base cells. It
can be strictly smaller than the whole tile. Completing the rim
of that tile preserves all the edges needed for the new rails.
-/

@[expose] public section

namespace GNRS.Flat.Channel.Fan
open SimpleGraph Set Disc List Tiles

variable {V : Type*} {G : SimpleGraph V} {n D a d r s k : ℕ}
  {o : Fin n} {x y : ℕ → Fin n} {U : Channel G n D}
  {S L R : Set V} {C : List V}

variable (h : U.Fan o a d x y)
include h

/-- Endpoints are the old pins. Both families of seam contacts
are allowed to traverse part of their own wheel block on row a. -/
theorem rails (C : List V) (sub : U.sector o a d (x d) (y d) ⊆ S)
    (left : L ⊆ S) (right : R ⊆ S) (dis : Disjoint L R)
    (first : ∀ i ≤ d, U.stop (a-1) (x i) ∈ L)
    (last : ∀ i ≤ d, U.stop (a-1) (y i) ∈ R) :
    ∃ A : Rails (tile G S C) S L R d (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y),
      ∀ r ≤ d, U.Arch o a r (x r) (y r) (A.path r) := by
  choose! P p using fun r (hr : r ≤ d) =>
    U.arch_exists h.pos (h.depth hr) (h.order hr)
  have body (r) (hr : r ≤ d) := (h.place hr (p r hr)).trans sub
  refine ⟨⟨P,left,right,dis,first,last,?_,body,?_⟩,p⟩
  · intro i hi
    have t := (p i hi).line
    exact ⟨t.first,t.last,t.chain.imp_of_mem_imp (fun _ _ u v e =>
      .inl ⟨e,body _ hi u,body _ hi v⟩),t.nd⟩
  intro i hi j hj ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact h.before lt hj (p i hi) (p j hj)
  exact (h.before lt hi (p j hj) (p i hi)).symm

/-- Interior radial paths and both endpoints stay in the reserved
sector even for the first and last pairs of rows. -/
theorem radial_sub (hr : r < d) {i : Fin n}
    (lo : offset o (x 0) < offset o i) (hi : offset o i < offset o (y 0)) :
    nodes (Depth.segment (U.start (a+r) i) (U.mid (a+r) i) (U.stop (a+r) i)) ⊆
      U.sector o a d (x d) (y d) := by
  obtain ⟨l,u⟩ := h.incl (Nat.zero_le d) le_rfl
  have rd : a+r < D := by have := h.room; omega
  intro z hz
  simp only [mem_nodes,Depth.segment,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|m|rfl
  · exact ⟨r,hr.le,i,l.trans lo.le,hi.le.trans u,U.core _ _ _ (U.first _ rd i)⟩
  · refine ⟨r+1,hr,i,l.trans lo.le,hi.le.trans u,?_⟩
    rw [U.next_row]
    exact .inr m
  refine ⟨r+1,hr,i,l.trans lo.le,hi.le.trans u,?_⟩
  rw [U.next_row]
  exact .inl (U.last _ rd i)
end GNRS.Flat.Channel.Fan
