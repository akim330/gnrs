import Proofs.Combinatorics.GNRSAssemblyMetric

/-!
# Reweighting a core after receipt of a scalar

In §7 of `Papers/gnrs-article.tex`, the upper cost on a core edge must
sometimes be exactly the increment of the incoming scalar. Reweight
the whole component before choosing a law. Its intrinsic distance
dominates both the absolute scalar increment and a fixed multiple of
ambient distance. No contraction of the scalar in the old metric is
needed for this step.
-/

noncomputable section
namespace GNRS.Assembly
open SimpleGraph Problem

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
  {T : Decomposition G n} {l : V → V → ℝ} {β δ : ℝ}

/-- Evaluate a finite law at a chosen vertex for each new column.
In particular columns away from the component may be filled arbitrarily. -/
def Law.columns (L : Law W) (f : V → W) : Law V where
  Ω := L.Ω
  finite := L.finite
  w := L.w
  pos := L.pos
  bit i x := L.bit i (f x)

/-- The scalar and the lower scale can be selected afresh on each component. -/
def coreWeight (d : V → V → ℝ) (u : V → ℝ) (δ : ℝ) (f : W → V) (x y : W) : ℝ :=
  max |u (f x) - u (f y)| (δ * d (f x) (f y))

/-- Apply the all-weights hypothesis, with no dependence of the lower
factor on the chosen component or the scalar. The upper cost on tight
edges is the absolute increment, which forces nesting by saturation. -/
theorem reweight [Fintype V] [Fintype W] (gc : G.Connected) (hl : Lengths G l)
    (hp : Prescribed H β) (hβ : 0 ≤ β) (hδ : 0 < δ) (f : W → V)
    (inj : Function.Injective f) (u : V → ℝ) :
    ∃ L : Law V,
      (∀ x y, L.oneMass (f x) - L.oneMass (f y) = u (f x) - u (f y)) ∧
      (∀ x y, β * (δ * distance G l (f x) (f y)) ≤ L.cost (f x) (f y)) ∧
      (∀ x y, L.cost (f x) (f y) ≤ distance H (coreWeight (distance G l) u δ f) x y) ∧
      ∀ x y, H.Adj x y → L.cost (f x) (f y) ≤ coreWeight (distance G l) u δ f x y := by
  let w := coreWeight (distance G l) u δ f
  have hw : Lengths H w := by
    constructor
    · intro x y e
      exact lt_max_of_lt_right (mul_pos hδ (hl.dist_pos gc (inj.ne e.ne)))
    · intro x y _
      unfold w coreWeight
      rw [abs_sub_comm,hl.dist_symm gc]
  have lipschitz (x y) : |u (f x) - u (f y)| ≤ distance H w x y := by
    obtain ⟨p,hp'⟩ := hw.shortest hp.1 x y
    rw [distance_eq hp']
    exact along_walk (d := fun a b => |u (f a) - u (f b)|) (by simp)
      (fun _ _ _ => abs_sub_le _ _ _) (fun _ _ _ => le_max_left ..) p
  have lower (x y) : δ * distance G l (f x) (f y) ≤ distance H w x y := by
    obtain ⟨p,hp'⟩ := hw.shortest hp.1 x y
    rw [distance_eq hp']
    refine along_walk (d := fun a b => δ * distance G l (f a) (f b))
      (by simp [hl.dist_zero gc]) ?_ (fun _ _ _ => le_max_right ..) p
    intro a b c
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hl.triangle gc _ _ _) hδ.le
  obtain ⟨L,hm,hd⟩ := hp.2 w hw (u ∘ f) lipschitz
  let _ := hp.1.nonempty
  have left := Function.leftInverse_invFun inj
  refine ⟨L.columns (Function.invFun f), ?_, ?_, ?_, ?_⟩
  · intro x y
    change L.oneMass (Function.invFun f (f x)) - L.oneMass (Function.invFun f (f y)) = _
    rw [left x,left y]
    exact hm x y
  · intro x y
    change _ ≤ L.cost (Function.invFun f (f x)) (Function.invFun f (f y))
    rw [left x,left y]
    exact (mul_le_mul_of_nonneg_left (lower x y) hβ).trans (hd x y).1
  · intro x y
    change L.cost (Function.invFun f (f x)) (Function.invFun f (f y)) ≤ _
    rw [left x,left y]
    exact (hd x y).2
  · intro x y e
    change L.cost (Function.invFun f (f x)) (Function.invFun f (f y)) ≤ _
    rw [left x,left y]
    exact (hd x y).2.trans (hw.dist_le_edge hp.1 e)

#print axioms Law.columns
#print axioms reweight

/-- Pointwise form of a prescribed-height estimate, used on subsets. -/
structure PairEstimate (d : V → V → ℝ) (u : V → ℝ) (β : ℝ) (L : Law V)
    (x y : V) : Prop where
  height : L.oneMass x - L.oneMass y = u x - u y
  lower : β * d x y ≤ L.cost x y
  upper : L.cost x y ≤ d x y

/-- With no exceptional vertices the piece is a single core component.
Its law at scale one meets both bounds on the restricted ambient metric. -/
theorem Pieces.whole [Fintype V] (P : Pieces T k) (hc : P.Cores 0 β)
    (hβ : 0 ≤ β) (gc : G.Connected) (hl : Lengths G l) (h : V → ℝ)
    (hh : ∀ x y, |h x - h y| ≤ distance G l x y) (i : Fin (n+1)) :
    ∃ L : Law V, ∀ x ∈ T.bag i, ∀ y ∈ T.bag i,
      PairEstimate (distance G l) h β L x y := by
  classical
  obtain ⟨Z,hZ,core⟩ := hc i
  have empty : Z = ∅ := (Set.ncard_eq_zero Z.toFinite).mp (Nat.eq_zero_of_le_zero hZ)
  subst Z
  rw [Set.compl_empty] at core
  let H := (P.piece i).induce Set.univ
  let inc : P.piece i →g H := ⟨fun x => ⟨x,Set.mem_univ _⟩, fun e => e⟩
  have conn := P.connected gc hl i
  obtain ⟨o⟩ := conn.nonempty
  let C := H.connectedComponentMk (inc o)
  let j : T.bag i → C.supp := fun x =>
    ⟨inc x, ConnectedComponent.sound ((conn.preconnected x o).map inc)⟩
  let f : C.supp → V := fun v => v.val.val.val
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (Subtype.ext (Subtype.ext e))
  obtain ⟨L,hm,lo,_,hi⟩ := reweight gc hl (core C) hβ zero_lt_one f inj h

  -- A compressed walk in the piece supplies the upper bound even if
  -- a shortest path uses vertices outside the bag.
  have edge (x y : T.bag i) (e : (P.piece i).Adj x y) :
      L.cost x.val y.val ≤ Pieces.weight G l (T.bag i) x y := by
    apply (hi (j x) (j y) e).trans
    rw [coreWeight,one_mul,max_eq_right (hh _ _)]
    exact le_rfl
  refine ⟨L,fun x hx y hy => ?_⟩
  let a : T.bag i := ⟨x,hx⟩
  let b : T.bag i := ⟨y,hy⟩
  refine ⟨hm (j a) (j b),?_,?_⟩
  · have lower := lo (j a) (j b)
    rw [one_mul] at lower
    exact lower
  · obtain ⟨p,hp⟩ := P.inside gc hl a b
    exact (along_walk (d := fun v w : T.bag i => L.cost v.val w.val)
      (fun _ => L.cost_self _) (fun _ _ _ => L.triangle _ _ _) edge p).trans hp

#print axioms Pieces.whole
end GNRS.Assembly
