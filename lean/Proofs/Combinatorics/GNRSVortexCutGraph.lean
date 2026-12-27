import Proofs.Combinatorics.GNRSVortexParts
import Proofs.Combinatorics.GNRSVortexSpokes

/-!
# Identifying the cut graph before and after pruning

On the ambient auxiliary vertex type, the edges of the graph Γ
of `sub:cut` in `Papers/gnrs-article.tex` are precisely the links
and all edges of the selected pole paths. They induce the connected
graph on retained vertices, including the isolated-pole case.
Every link has two ordinary endpoints. The vertices of the host
to be deleted are exactly the ordinary vertices of this graph.
-/

noncomputable section
namespace GNRS.Vortex.Forest
open SimpleGraph Sum

variable {V P : Type*} [Fintype V] {G F : SimpleGraph V} {Y T : Set V}
  {l : V → V → ℝ} (A : Forest G F Y T l) (π : T → P)
  (B : SimpleGraph (Y ⊕ P)) (J : Set (Sym2 (Y ⊕ P)))

/-- A link is an ordinary base edge, both for the edges used in
tree completion and the extra edges found by the dual tree. -/
theorem link_ordinary (ho : (A.poles π).graph ≤ B) (hb : B ≤ auxiliary F Y T π)
    (hj : J ⊆ (auxiliary F Y T π).edgeSet \ B.edgeSet)
    {u v : Y ⊕ P} (h : s(u, v) ∈ A.links π B J) :
    ∃ x y : Y, u = inl x ∧ v = inl y ∧ F.Adj x y := by
  rcases h with ⟨e, h⟩ | h
  · exact A.extra_ordinary π (hb e) h
  · obtain ⟨e, hn⟩ := hj h
    exact A.extra_ordinary π e (fun he => hn (ho he))

variable [Finite P]

/-- The edge set of Γ as a subset of the original auxiliary edges.
This presentation is convenient when referring to dual edges by
their primal representatives. -/
def gamma : Set (Sym2 (Y ⊕ P)) :=
  A.links π B J ∪ {e | ∃ x ∈ A.keep π B J, e ∈ ((A.poles π).route (inl x)).edges}

/-- Every vertex visited on a selected pole path is retained. -/
lemma retained_visit {S : Finset Y} {x : Y} (hx : x ∈ S) {v : Y ⊕ P}
    (hv : v ∈ ((A.poles π).route (inl x)).support) : v ∈ A.retained S := by
  cases v with
  | inl z => exact (A.retained_path π S z).mpr ⟨x, hx, hv⟩
  | inr p => exact A.retained_pole _ _

/-- A Γ-edge is exactly an edge of the tree or residual set whose
two endpoints are retained. -/
theorem mem_gamma (ho : (A.poles π).graph ≤ B)
    (hj : J ⊆ (auxiliary F Y T π).edgeSet \ B.edgeSet) (u v : Y ⊕ P) :
    s(u, v) ∈ A.gamma π B J ↔
      u ∈ A.retained (A.keep π B J) ∧ v ∈ A.retained (A.keep π B J) ∧
        (B ⊔ fromEdgeSet J).Adj u v := by
  constructor
  · rintro (h | ⟨x, hx, he⟩)
    · refine ⟨A.retained_link π B J h (Sym2.mem_mk_left _ _),
        A.retained_link π B J h (Sym2.mem_mk_right _ _), ?_⟩
      rcases h with h | h
      · exact .inl h.1
      · have e : (auxiliary F Y T π).Adj u v := (hj h).1
        exact .inr ⟨h, e.ne⟩
    · let p := (A.poles π).route (inl x)
      exact ⟨A.retained_visit π hx (p.fst_mem_support_of_mem_edges he),
        A.retained_visit π hx (p.snd_mem_support_of_mem_edges he),
        .inl (ho (p.edges_subset_edgeSet he))⟩
  · rintro ⟨hu, hv, e | e⟩
    · by_cases hf : (A.poles π).graph.Adj u v
      · exact .inr ((A.retained_edge π _ hu hv).mp hf)
      · exact .inl (.inl ⟨e, hf⟩)
    · exact .inl (.inr ((fromEdgeSet_adj _).mp e).1)

lemma gamma_subset (ho : (A.poles π).graph ≤ B) (hb : B ≤ auxiliary F Y T π)
    (hj : J ⊆ (auxiliary F Y T π).edgeSet \ B.edgeSet) :
    A.gamma π B J ⊆ (auxiliary F Y T π).edgeSet := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    rcases ((A.mem_gamma π B J ho hj u v).mp he).2.2 with h | h
    · exact hb h
    · exact (hj ((fromEdgeSet_adj _).mp h).1).1

omit [Finite P] in
/-- A vertex survives as an ordinary vertex of Γ exactly when its
image in the host is selected for deletion. -/
theorem deleted (S : Finset Y) :
    Subtype.val '' {x : Y | inl x ∈ A.retained (P := P) S} = A.cut S := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hv
    exact ⟨⟨v, A.cut_subset S hv⟩, hv, rfl⟩

#print axioms link_ordinary
#print axioms retained_visit
#print axioms mem_gamma
#print axioms gamma_subset
#print axioms deleted

end GNRS.Vortex.Forest
