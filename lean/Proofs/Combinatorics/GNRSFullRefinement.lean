import Proofs.Combinatorics.GNRSCombined
import Proofs.Combinatorics.GNRSRealRefinement
import Proofs.Combinatorics.GNRSStage

/-!
# Simultaneous realization of all original probe tests

The successful tests in §6 of `Papers/gnrs-article.tex` can use one
subdivision. Index all original demands, all retained level and test
indices, and all the finite sampled labels. `Tight.refine_witnesses`
handles the true instances, including every visit of the final graph
walk. Put the marks needed for the edge budget into the starting mesh,
before realizing these witnesses.
-/

noncomputable section
open scoped Classical
namespace GNRS.Changing
open SimpleGraph Trace ProbeLaw Picked

variable {V α Λ Ω Ψ ι : Type*} {G : SimpleGraph V} [Fintype V]
  {T : Tight G} {o : V} {M : Finset T.Point}

/-- The canonical inclusion of all original vertices of a refinement. -/
def old (T : Tight G) {M : Finset T.Point}
    (hv : ∀ v, T.network.pt v ∈ M) (v : V) : M := ⟨T.network.pt v, hv v⟩

namespace Setup

variable [DecidableEq ι] [Fintype ι] [Fintype Λ] [Fintype Ω] [Fintype Ψ]
  (D : Setup T.Point Λ Ω Ψ ι)

/-- An arbitrary extra set of marks is allowed in the witness mesh. -/
theorem ready_refinement (ho : D.o = T.network.pt o)
    (I : Finset α) (x y : α → V) (W : Finset T.Point) :
    ∃ M : Finset T.Point, W ⊆ M ∧ ∃ hv : ∀ v, T.network.pt v ∈ M,
      Ready (T.subnetwork M) D (old T hv o) I (old T hv ∘ x) (old T hv ∘ y) := by
  let U := I × D.levels × D.tests × Sample Ω Ψ ι × Λ
  let center (p : U) := T.network.pt (x p.1)
  let test (p : U) := (D.law p.2.1 p.2.2.1).probe p.2.2.2.1
    (D.part p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  let radius (p : U) := RecordBlocks.scale p.2.1
  let tol (p : U) := D.κ * demand T.network x y p.1
  obtain ⟨M,hW,hv,_,_,h⟩ := T.refine_witnesses W D.o center test D.a radius tol D.tilt.le
  refine ⟨M, hW, hv, ?_⟩
  intro j hj n hn s a i hi hw
  let p : U := (⟨i,hi⟩,⟨j,hj⟩,⟨n,hn⟩,s,a)
  obtain ⟨z,hz,_,path⟩ := h p hw
  obtain ⟨hout,q,_,hq⟩ := path M (Finset.Subset.refl M)
    (old T hv o) ⟨z,hz⟩ (old T hv (x i)) ho.symm rfl rfl
  exact ⟨⟨z,hz⟩,hout,q,hq⟩

/-- One subdivision has both the deterministic edge estimate and
all the required witnesses. -/
theorem full_refinement (ho : D.o = T.network.pt o)
    (A : Picked D) (I : Finset α) (x y : α → V) :
    ∃ M : Finset T.Point, D.V ⊆ M ∧ ∃ hv : ∀ v, T.network.pt v ∈ M,
      Ready (T.subnetwork M) D (old T hv o) I (old T hv ∘ x) (old T hv ∘ y) ∧
      A.Budget (T.subnetwork M) (4 * Shifts.bound A.cap) := by
  obtain ⟨W,hW,_,he⟩ := T.refine_edge_sum D.V D.levels A.centers D.b A.rate
  obtain ⟨M,hM,hv,hr⟩ := D.ready_refinement ho I x y W
  exact ⟨M,hW.trans hM,hv,hr,he M hM⟩

end Setup

variable {k : ℕ} {θ c : ℝ} {P : Parameters k θ}

namespace Stage

variable (B : Stage T P o)

/-- The old net supplies assignments for all points of every refinement. -/
def projection (M : Finset T.Point) : Projection B.setup (T.subnetwork M) where
  point v := (B.fine_net v.val).choose
  mem v := (B.fine_net v.val).choose_spec.1
  close v := (B.fine_net v.val).choose_spec.2

/-- The graph, shortening and sampling hypotheses meet at the same
refinement. The input `rad` applies there, with arbitrary tight
reweightings on this fixed subdivision graph. -/
theorem tests_ready (A : Picked B.setup) (ha : A.toRates = B.rates)
    (I : Finset α) (x y : α → V) (hd : ∀ i ∈ I, 1 ≤ demand T.network x y i)
    (hv : ∀ v, T.network.pt v ∈ M)
    (ready : Ready (T.subnetwork M) B.setup (old T hv o) I (old T hv ∘ x) (old T hv ∘ y))
    (hc : 0 < c) (rad : SuffixInput (T.subdivision M) (Calibration.a k / 16) θ c) :
    Nonempty (Tests A (T.subnetwork M) I (old T hv ∘ x) (old T hv ∘ y) k θ c) := by
  have he : A.τ = P.τ := congrArg Rates.τ ha
  have ht : A.τ ≤ B.setup.κ / 1000 := he.le.trans P.tiny_κ
  have hs : A.τ ≤ B.setup.b / 1000 := he.le.trans P.tiny
  exact ⟨{
    gc := T.sub_connected M hv
    hg := T.sub_geodesic M hv
    ex := T.sub_excludes M B.hk B.ex
    height := rfl
    hd := hd
    origin := old T hv o
    ready := ready
    assignment := B.projection M
    room := P.margin
    pad := Calibration.A_scale k
    bounds := ⟨P.theta.le,P.suffix,ht,P.small_b,hs,P.tiny_b⟩
    hc := hc.le
    rad := rad }⟩

end Stage

#print axioms Setup.ready_refinement
#print axioms Setup.full_refinement
#print axioms Stage.projection
#print axioms Stage.tests_ready

end GNRS.Changing
