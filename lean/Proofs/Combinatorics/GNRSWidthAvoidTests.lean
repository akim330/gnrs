module

public import Proofs.Combinatorics.GNRSWidthAvoidEdges

/-!
# Both retirement tests from the separator schedule

In `sub:widthsep` of `Papers/gnrs-article.tex`, the launch test
uses a later occurrence directly. The gap test uses a nearest
retirement point as a proxy for the endpoint. Station choices
are determined by the true geometry and precede every fresh draw.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Avoid Chop Metric

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k N : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a α : ℝ} {h : V → ℝ} (P : Display T l h k a)
  {o : V}

/-- Choose experiments for all stations first, and then test the one
global law on every route and every separating edge. -/
theorem tests (W : Pieces T k) (ho : o ∈ T.bag 0) (engine : P.SeparatorEngine α N)
    (ha : 0 < α) (small : α ≤ 1) (hn : 0 < N)
    (cfgL : Parameters k (perScale k a) α 1 (1/2))
    (cfg : Parameters k (perScale k a)
      (α*radius k*(1/(10*(200*threshold k N cfgL.δ)))/12) 1 (1/4)) :
    ∃ E : Law P.X, P.Compatible E ∧ P.OnRoutes W ho E N cfgL.δ cfg.δ := by
  let _ := P.hl.metric P.gc
  let K := threshold k N cfgL.δ
  have big : 1 ≤ 200*K := by
    have h : 1 ≤ K := threshold_one k hn cfgL.positive
    linarith only [h]
  choose Q free success using fun b => P.separator big cfgL cfg ha small
    (Decomposition.launch_nonempty W o b) (launch_sub ho b)
  obtain ⟨E,fit,sample⟩ := engine W o ho K Q free
  refine ⟨E,fit,?_⟩
  intro i j x hx y hy s sep _ outside
  let C := T.chain i
  let A := C.route W P.gc P.hl hx ho
  let F := P.restrict E
  have station (t : ℕ) (td : t ≤ C.depth) :
      (A.P t : Set V) = T.launchSet o (C.node t) :=
    C.route_launch W P.gc P.hl hx ho td
  have d (t : ℕ) (td : t ≤ C.depth) (q : V) :
      A.d q t = P.toBag (T.launchSet o (C.node t)) q := by
    rw [Schedule.Route.d,station _ td]
    rfl
  refine ⟨P.upper_cost fit, F.triangle, F.nonneg _ _, upper_one k,
    initial_pos hn cfgL.positive,rfl,gapLoss_one _ _ _,?_,?_⟩
  · intro b sb u bu ur un z hz
    change initial N cfgL.δ * A.d z b ≤ F.cost y z
    rcases (show 0 ≤ A.d z b from infDist_nonneg).eq_or_lt with eq | pos
    · rw [← eq,mul_zero]
      exact F.nonneg _ _
    have bd : b ≤ C.depth := by
      by_contra! late
      have same : b = u := Nat.le_antisymm bu (un.trans late)
      subst u
      exact pos.ne' (infDist_zero_of_mem (show z ∈ (A.P b : Set V) from hz))
    rw [d b bd] at pos ⊢
    rw [F.symm]
    apply initial_bound
    rw [← P.hl.dist_zero P.gc z]
    exact sample i j x hx y hy s b b u sep sb le_rfl bd bu un ur outside
      z hz z _ _ (mul_pos cfgL.positive pos)
      (P.margin (Decomposition.launch_nonempty W o (C.node b)) cfgL.small z)
      (fun h0 base => (success _ h0 base).1 z pos)
  intro b t st tn live pos test
  obtain ⟨bt,tr⟩ := (A.mem_live tn).mp live
  have td : t ≤ C.depth := by
    by_contra! late
    have same : t = C.depth + 1 := Nat.le_antisymm tn late
    have leaf : x ∈ A.P t := by rw [same]; exact C.route_leaf W P.gc P.hl hx ho
    exact pos.ne' (infDist_zero_of_mem (show x ∈ (A.P t : Set V) from leaf))
  have bd := bt.trans td
  have mon : A.d x t ≤ A.d x b :=
    A.nested _ le_rfl x (C.route_leaf W P.gc P.hl hx ho) b t bt tn
  let B := T.launchSet o (C.node b)
  let S := T.launchSet o (C.node t)
  have ht : 0 < P.toBag S x := (show 0 < A.d x t from pos).trans_eq (d t td x)
  have ordered : P.toBag S x ≤ P.toBag B x :=
    (d t td x).symm.trans_le (mon.trans_eq (d b bd x))
  have hit : ∃ z ∈ S, distance G l x z + P.toBag B z ≤ P.toBag B x := by
    obtain ⟨z,hz,cross⟩ := C.route_hit W P.gc P.hl hx ho bt tn
    have mem : z ∈ (A.P t : Set V) := hz
    rw [station _ td] at mem
    refine ⟨z,mem,?_⟩
    change distance G l x z + A.d z b ≤ A.d x b at cross
    rw [d b bd,d b bd] at cross
    exact cross
  have cases : P.toBag B x ≤ 200*K*P.toBag S x ∨
      ∃ u ∈ S, P.toBag S x = distance G l x u ∧ ∀ v ∈ S,
        distance G l u v ≤ P.toBag S x / 4 ∨ 10*P.toBag B x < distance G l u v := by
    rcases test with close | ⟨u,hu,near,split⟩
    · left
      exact (d b bd x).symm.trans_le (close.trans_eq
        (congrArg (fun v => 200*K*v) (d t td x)))
    have mem : u ∈ (A.P t : Set V) := hu
    rw [station _ td] at mem
    refine Or.inr ⟨u,mem,(d t td x).symm.trans near,?_⟩
    intro v hv
    have mv : v ∈ (A.P t : Set V) := by rw [station _ td]; exact hv
    rcases split v mv with yes | no
    · exact Or.inl (yes.le.trans_eq (congrArg (· / 4) (d t td x)))
    · exact Or.inr ((congrArg (10 * ·) (d b bd x)).symm.trans_lt no)
  let u := A.retire K b
  have count : u ≤ C.depth + 1 := A.retire_le K (bt.trans tn)
  obtain ⟨z,hz,eq⟩ := (A.P u).finite_toSet.isCompact.exists_infDist_eq_dist
    (Finset.coe_nonempty.mpr (A.nonempty u count)) x
  change A.d x u = distance G l x z at eq
  have low := sample i j x hx y hy s b t u sep st bt td tr count le_rfl outside
    z hz x _ _ (mul_pos cfg.positive ht)
    (P.margin (Decomposition.launch_nonempty W o (C.node t)) cfg.small x)
    (fun h0 base => (success (C.node b) h0 base).2 x S ⟨_,launch_sub ho _⟩ ht ordered hit cases)
  change A.d x t ≤ gapLoss k N cfg.δ * max (F.cost y x) (A.d x u)
  rw [d _ td,eq]
  refine gap_bound hn cfg.positive (P.hl.dist_nonneg P.gc x z) low ?_
  change F.cost z y ≤ upper k * distance G l x z + F.cost y x
  rw [P.hl.dist_symm P.gc x z,F.symm y x]
  exact (F.triangle z x y).trans (add_le_add (P.upper_cost fit z x) le_rfl)

end GNRS.Width.Display
