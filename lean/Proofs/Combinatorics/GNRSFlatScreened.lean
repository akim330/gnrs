module

public import Proofs.Combinatorics.GNRSFlatPacked
public import Proofs.Combinatorics.GNRSFlatCorners
public import Proofs.Combinatorics.GNRSGridRouteTuple

/-!
# Finding a clean window with no corner cross

Eliminating long jumps uses only a bounded deletion set. The
remaining windows can be used independently, since even their hulls
are disjoint. If all their four-terminal tests fail, the resulting
switches supply a clique minor.
-/

@[expose] public section

namespace GNRS.Flat.Layout
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {w h p s N : ℕ}
  (L : Layout w h p s N) (M : Mesh G w h)

/-- Both costs depend only on the excluded clique order. -/
def exceptions (p : ℕ) := 8*Mesh.jumpCost p
def count (p : ℕ) := 5*exceptions p + Bend.PairGrid.needed p

theorem screened (large : count p ≤ N)
    (avoid : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ (Z : Set V) (i : Fin N) (f : Fin 4 → V), Z.ncard ≤ exceptions p ∧
      (L.layers M).Clean G Z i ∧ L.Corners M i f ∧ NoCross G (L.patch M Z i) f := by
  have sparse : (L.layers M).Sparse G (Mesh.jumpCost p) := by
    intro k hk P pack
    exact lt_of_not_ge (fun enough => avoid ((L.aligned M hk).clique pack enough))
  obtain ⟨Z,E,bound,small,out⟩ := (L.layers M).screen sparse
  let q := Bend.PairGrid.needed p
  have kept : q ≤ (Finset.univ \ E).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
    rw [Finset.card_univ,Fintype.card_fin] at this
    change 5*(8*Mesh.jumpCost p)+q ≤ N at large
    omega
  obtain ⟨e,mem⟩ := Grid.Route.select _ kept
  have clean (i) := out (e i) (Finset.mem_sdiff.mp (mem i)).2
  have size : (Z : Set V).ncard ≤ exceptions p := by
    rw [Set.ncard_coe_finset]
    exact bound
  by_contra none
  apply avoid
  have positive : 0 < w := by
    have hq : 0 < q := by unfold q Bend.PairGrid.needed; omega
    exact lt_of_le_of_lt (Nat.zero_le _) (L.width (e ⟨0,hq⟩))
  have switches (i) : ∃ S : Mesh.Switch M (L.frame positive),
      S.a = L.left 7 (e i) ∧ S.b = L.right 7 (e i) ∧ S.c = L.left 7 (e i) ∧
      S.d = L.right 7 (e i) ∧ S.region ⊆ L.patch M Z (e i) := by
    obtain ⟨f,hf⟩ := L.choose_corners M (e i)
    exact hf.switch positive (fun h => none ⟨Z,_,f,size,clean i,hf,h⟩)
  choose S a b c d sub using switches
  have sorted (i j) (lt : i < j) : L.right 7 (e i) < L.left 7 (e j) := by
    have := L.gap (show 7 ≤ 8 by decide) (e.strictMono lt)
    omega
  have up (i j) (lt : i < j) : (S i).b < (S j).a := by
    rw [b,a]
    exact sorted i j lt
  have down (i j) (lt : i < j) : (S i).d < (S j).c := by
    rw [d,c]
    exact sorted i j lt
  refine (Mesh.Switch.assemble S up down ?_).clique le_rfl
  intro i j ne
  have diff := e.injective.ne ne
  exact ((clean i).apart diff (show 7 < 8 by decide)).mono (sub i)
    ((sub j).trans (hull_mono _ _ _ ((L.layers M).mono (by decide) le_rfl _)))

end GNRS.Flat.Layout
