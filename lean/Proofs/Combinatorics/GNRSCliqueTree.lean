import Proofs.Combinatorics.GNRSCliqueSide
import Proofs.Combinatorics.GNRSApplyAssembly

/-!
# Clique exclusion in a tree of pieces

Prove the localization of complete minors from §12 of
`Papers/gnrs-article.tex` for the very pieces used by the assembly
theorem. Start with the union before deletions and peel pieces in
reverse order. At every step running intersection and the restored
cliques allow the restriction of a whole branch-set model.
-/

noncomputable section
namespace GNRS.Assembly
open SimpleGraph Problem

universe u
variable {V : Type*} {G : SimpleGraph V} {n k r : ℕ} {T : Decomposition G n}

namespace Pieces
variable (P : Pieces T k)

/-- Union before deletions of the pieces strictly before index `m`.
Keep all vertices, including isolated ones in later bags. -/
def prior (m : ℕ) : SimpleGraph V where
  Adj x y := ∃ i : Fin (n+1), i.val < m ∧ ∃ hx : x ∈ T.bag i, ∃ hy : y ∈ T.bag i,
    (P.piece i).Adj ⟨x,hx⟩ ⟨y,hy⟩
  symm := ⟨by rintro x y ⟨i,h,hx,hy,e⟩; exact ⟨i,h,hy,hx,e.symm⟩⟩
  loopless := ⟨by rintro x ⟨_,_,_,_,e⟩; exact e.ne rfl⟩

/-- Vertices covered before placing a particular bag. -/
def old (T : Decomposition G n) (i : Fin (n+1)) : Set V :=
  {x | ∃ j, j < i ∧ x ∈ T.bag j}

/-- The earlier union and the last bag may meet only on the input
to that bag, a clique in it and in its earlier parent. -/
lemma touch_old {i : Fin (n+1)} {x : V} (h : x ∈ old T i) (hi : x ∈ T.bag i) :
    i ≠ 0 ∧ x ∈ T.input i := by
  obtain ⟨j,lt,hj⟩ := h
  have ne : i ≠ 0 := ((Fin.zero_le _).trans_lt lt).ne'
  rw [Decomposition.input, ite_eq_right ne]
  exact ⟨ne, hi, T.running lt hi hj⟩

lemma split_last (i : Fin (n+1)) {x y : V} (e : (P.prior (i.val+1)).Adj x y) :
    (P.prior i.val).Adj x y ∨
      ∃ hx : x ∈ T.bag i, ∃ hy : y ∈ T.bag i, (P.piece i).Adj ⟨x,hx⟩ ⟨y,hy⟩ := by
  obtain ⟨j,lt,hx,hy,e⟩ := e
  rcases (show j ≤ i from Nat.le_of_lt_succ lt).lt_or_eq with h | rfl
  · exact .inl ⟨j,h,hx,hy,e⟩
  · exact .inr ⟨hx,hy,e⟩

lemma cover_last (i : Fin (n+1)) : EdgeCover (P.prior (i.val+1)) (old T i) (T.bag i) := by
  intro x y e
  rcases P.split_last i e with ⟨j,lt,hx,hy,_⟩ | ⟨hx,hy,_⟩
  · exact .inl ⟨⟨j,lt,hx⟩,⟨j,lt,hy⟩⟩
  · exact .inr ⟨hx,hy⟩

/-- All edges needed on the earlier side are present, since the
parent contains the whole joining clique. -/
lemma to_prior (i : Fin (n+1)) (x y : old T i) (ne : x.val ≠ y.val)
    (e : (P.prior (i.val+1)).Adj x.val y.val ∨ x.val ∈ T.bag i ∧ y.val ∈ T.bag i) :
    (P.prior i.val).Adj x.val y.val := by
  have both : (P.prior i.val).Adj x.val y.val ∨ x.val ∈ T.bag i ∧ y.val ∈ T.bag i := by
    rcases e with e | h
    · rcases P.split_last i e with h | ⟨hx, hy, _⟩
      · exact .inl h
      · exact .inr ⟨hx,hy⟩
    · exact .inr h
  rcases both with h | ⟨hx,hy⟩
  · exact h
  obtain ⟨ni, xin⟩ := touch_old x.property hx
  have yin := (touch_old y.property hy).2
  have hit (z : V) (h : z ∈ T.input i) : z ∈ T.bag (T.parent i) := by
    rw [Decomposition.input, ite_eq_right ni] at h
    exact h.2
  exact ⟨T.parent i, T.earlier i ni, hit _ xin, hit _ yin,
    P.clique i ni _ (.inr rfl) _ _ xin yin (fun h => ne (congrArg (fun z : T.bag (T.parent i) => z.val) h))⟩

/-- The same overlap is a clique in the last piece itself. -/
lemma to_last (i : Fin (n+1)) (x y : T.bag i) (ne : x ≠ y)
    (e : (P.prior (i.val+1)).Adj x.val y.val ∨ x.val ∈ old T i ∧ y.val ∈ old T i) :
    (P.piece i).Adj x y := by
  have both : (P.piece i).Adj x y ∨ x.val ∈ old T i ∧ y.val ∈ old T i := by
    rcases e with e | h
    · rcases P.split_last i e with ⟨j,lt,hx,hy,_⟩ | ⟨_,_,e⟩
      · exact .inr ⟨⟨j,lt,hx⟩,⟨j,lt,hy⟩⟩
      · exact .inl e
    · exact .inr h
  rcases both with h | ⟨hx,hy⟩
  · exact h
  obtain ⟨ni, xin⟩ := touch_old hx x.property
  exact P.clique i ni _ (.inl rfl) _ _ xin (touch_old hy y.property).2 ne

/-- A model either restricts to the last bag or survives its removal. -/
lemma step (hr : 2 ≤ r) (i : Fin (n+1))
    (h : Minor (⊤ : SimpleGraph (Fin r)) (P.prior (i.val+1))) :
    Minor (⊤ : SimpleGraph (Fin r)) (P.prior i.val) ∨
    Minor (⊤ : SimpleGraph (Fin r)) (P.piece i) := by
  obtain ⟨B,hc,hd,ht⟩ := h
  have s := P.cover_last i
  rcases s.clique_side hr B ht with meet | meet
  · exact .inl (s.model B hc hd ht meet Subtype.val Subtype.val_injective (P.to_prior i))
  · exact .inr (s.swap.model B hc hd ht meet id Function.injective_id (P.to_last i))

/-- Every complete minor of order at least two is present already
in one of the pieces. The final host need not be connected. -/
theorem clique_in_piece (hr : 2 ≤ r) (h : Minor (⊤ : SimpleGraph (Fin r)) G) :
    ∃ i, Minor (⊤ : SimpleGraph (Fin r)) (P.piece i) := by
  have all : Minor (⊤ : SimpleGraph (Fin r)) (P.prior (n+1)) := by
    apply h.injective_map id Function.injective_id
    intro x y e
    obtain ⟨i, hx, hy, e⟩ := P.carries e
    exact ⟨i, i.isLt, hx, hy, e⟩
  suffices ∀ m ≤ n+1, Minor (⊤ : SimpleGraph (Fin r)) (P.prior m) →
      ∃ i, Minor (⊤ : SimpleGraph (Fin r)) (P.piece i) from this _ le_rfl all
  intro m
  induction m with
  | zero =>
    rintro _ ⟨B, _, _, ht⟩
    let a : Fin r := ⟨0, by omega⟩
    let b : Fin r := ⟨1, by omega⟩
    have ne : a ≠ b := by simp [a, b]
    obtain ⟨_, _, _, _, i, lt, _⟩ := ht a b ((top_adj _ _).mpr ne)
    exact (Nat.not_lt_zero i.val lt).elim
  | succ m ih =>
    intro le hm
    let i : Fin (n+1) := ⟨m, le⟩
    rcases P.step hr i hm with left | right
    · exact ih (Nat.le_of_succ_le le) left
    · exact ⟨i,right⟩

/-- A tree of arbitrary depth and adhesion sizes cannot create
a complete minor excluded by every piece. A singleton minor only
needs vertex coverage. An empty minor exists even in the root. -/
theorem excludes (ex : ∀ i, ¬ Minor (⊤ : SimpleGraph (Fin r)) (P.piece i)) :
    ¬ Minor (⊤ : SimpleGraph (Fin r)) G := by
  intro hm
  by_cases hr : 2 ≤ r
  · obtain ⟨i,h⟩ := P.clique_in_piece hr hm
    exact ex i h
  have small : r = 0 ∨ r = 1 := by omega
  rcases small with rfl | rfl
  · exact ex 0 (empty_minor _ _)
  · obtain ⟨B,hc,_,_⟩ := hm
    obtain ⟨x⟩ := (hc 0).nonempty
    obtain ⟨i,hi⟩ := T.cover x.val
    let y : T.bag i := ⟨_,hi⟩
    apply ex i
    refine ⟨fun _ => {y}, fun _ => ?_, fun a b ne => (ne (Subsingleton.elim a b)).elim,
      fun a b e => (e.ne (Subsingleton.elim a b)).elim⟩
    exact (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨y,rfl⟩, by rintro ⟨z, hz⟩; change z = y at hz; subst z; exact .rfl⟩

end Pieces

/-- Conditional application to repeated sums. No clique exclusion or
padding hypothesis is needed on the final host. -/
theorem AssemblyTheorem.on_excluding_pieces (assm : AssemblyTheorem.{u})
    (r k b : ℕ) {β : ℝ} (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ (n : ℕ) (T : Decomposition G n) (P : Pieces T k),
        (∀ i, ¬ Minor (⊤ : SimpleGraph (Fin r)) (P.piece i)) →
        P.Cores b β → Prescribed G c := by
  obtain ⟨c,hc,hc',h⟩ := assm.on_pieces r k b hb
  exact ⟨c,hc,hc',fun V _ G gc n T P ex => h V G gc (P.excludes ex) n T P⟩

#print axioms Pieces.touch_old
#print axioms Pieces.split_last
#print axioms Pieces.cover_last
#print axioms Pieces.to_prior
#print axioms Pieces.to_last
#print axioms Pieces.step
#print axioms Pieces.clique_in_piece
#print axioms Pieces.excludes
#print axioms AssemblyTheorem.on_excluding_pieces

end GNRS.Assembly
