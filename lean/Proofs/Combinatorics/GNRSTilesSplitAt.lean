import Proofs.Combinatorics.GNRSTilesLadder

/-!
# Exact separation by a stable bar

The two induced pieces meet on the bar and account for every
edge. This is stronger than an assertion about the locations of
paths. It allows the two pieces to be used in different subsequent
disk and surface constructions.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set
open GNRS.Strip (Corners)

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y P Q U₀ U₁ U₂ O₀ O₁ O₂ : List V} {a b c x y z w : V}
  {S T A B C D K F : Set V} {d : Corners V}
  {l r i j t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

/-- A separation of a support S, remembering the exact seam K. -/
structure SplitAt (G : SimpleGraph V) (S A B K : Set V) : Prop where
  cover : A ∪ B = S
  meet : A ∩ B = K
  edges : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → x ∈ A ∧ y ∈ A ∨ x ∈ B ∧ y ∈ B

namespace SplitAt
variable (h : SplitAt G S A B K)
include h

theorem left : A ⊆ S := Set.subset_union_left.trans h.cover.subset
theorem right : B ⊆ S := Set.subset_union_right.trans h.cover.subset

theorem flip : SplitAt G S B A K :=
  ⟨(Set.union_comm _ _).trans h.cover,(Set.inter_comm _ _).trans h.meet,
    fun x hx y hy e => (h.edges x hx y hy e).symm⟩

theorem stay (sub : T ⊆ S) (conn : (G.induce T).Connected)
    (off : Disjoint K T) (tx : x ∈ T) (ax : x ∈ A) : T ⊆ A := by
  intro y ty
  apply Disc.propagate conn tx ax _ ty
  intro u tu v tv e au
  exact ((h.edges _ (sub tu) _ (sub tv) e).resolve_right
    (fun b => Set.disjoint_left.mp off (h.meet.subset ⟨au,b.1⟩) tu)).2

theorem excluded (sub : T ⊆ A) (off : Disjoint K T) : Disjoint B T :=
  Set.disjoint_left.mpr fun _ b t => Set.disjoint_left.mp off (h.meet.subset ⟨sub t,b⟩) t

/-- An intact bar based at an inherited rim vertex stays on
that side and has no extra contacts with the new perimeter. -/
theorem carry (t : Ear.Thread G S (nodes L) x y T) (off : Disjoint K T)
    (inside : nodes M ⊆ A) (sub : nodes M ⊆ nodes L ∪ K)
    (hx : x ∈ M) (hy : y ∈ M) : Ear.Thread G A (nodes M) x y T :=
  ⟨h.stay t.sub t.conn off t.left (inside hx),t.conn,t.left,t.right,hx,hy,t.ne,
    fun z hz m => t.ends z hz ((sub m).resolve_right (Set.disjoint_right.mp off hz))⟩

omit h

theorem of_slice (s : Slice G S a c W O P) :
    SplitAt G S (GNRS.Strip.retain G S P O) (GNRS.Strip.retain G S P W) (nodes P) := by
  constructor
  · refine Eq.trans ?_ s.all.symm
    ext x
    simp only [GNRS.Strip.retain,Set.mem_union]
    tauto
  · apply Set.Subset.antisymm
    · rintro x ⟨h|h,k|k⟩
      · exact h
      · exact h
      · exact k
      exact (Set.disjoint_left.mp s.apart k h).elim
    exact Set.subset_inter Set.subset_union_left Set.subset_union_left
  intro x hx y hy e
  have old : x ∈ nodes P ∨ x ∈ bank G (S \ nodes P) (nodes O) ∨
      x ∈ bank G (S \ nodes P) (nodes W) := s.all.subset hx
  rcases old with m|m|m
  · rcases s.all.subset hy with n|n|n
    · exact .inl ⟨.inl m,.inl n⟩
    · exact .inl ⟨.inl m,.inr n⟩
    exact .inr ⟨.inl m,.inr n⟩
  · exact .inl ⟨.inr m,Slice.closed m hy e⟩
  exact .inr ⟨.inr m,Slice.closed m hy e⟩

#print axioms SplitAt
#print axioms left
#print axioms right
#print axioms flip
#print axioms stay
#print axioms excluded
#print axioms carry
#print axioms of_slice

end SplitAt
end GNRS.Tiles
