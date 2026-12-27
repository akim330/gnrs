import Proofs.Combinatorics.GNRSAssemblyReweight
import Proofs.Combinatorics.GNRSExtendJoint

/-!
# Reweighted cell bits for the GNRS assembly theorem

In §7 of `Papers/gnrs-article.tex`, reweight a core only after
receiving the scalar. A short walk *before* reweighting stays in a
single component. Carry that component along the walk while adding
the new edge bounds. This gives the radius needed for `Marking.hit`
without assuming that distances on an induced core are ambient ones.
-/

noncomputable section
namespace GNRS.Assembly.Core
open SimpleGraph Problem Finset
open scoped Classical

variable {V W : Type*} {H : SimpleGraph W} {Z : Set W} {f : W → V}
  {u : V → ℝ} {d : V → V → ℝ} {R β δ : ℝ} {C : Set V}

/-- A cell law has both disagreement estimates. Along a sufficiently
steep edge the mass of downward changes must be zero. -/
def Marked (H : SimpleGraph W) (f : W → V) (d : V → V → ℝ) (C : Set V)
    (R β δ : ℝ) (u : V → ℝ) (L : Law V) : Prop :=
  ∀ x, f x ∈ C → ∀ y, f y ∈ C →
    Real.exp (-4) / (2 * R) * (β * (δ * d (f x) (f y))) ≤ L.cost (f x) (f y) ∧
    L.cost (f x) (f y) ≤ d (f x) (f y) / R ∧
    (H.Adj x y → δ * d (f x) (f y) ≤ u (f y) - u (f x) →
      L.dropMass (f x) (f y) ≤ 0)

/-- Saturation prevents a positive-mass row from falling. Null rows
need not be changed since this statement only controls their mass. -/
lemma drop_le_zero (L : Law V) {x y : V} (hs : L.cost x y ≤ L.oneMass y - L.oneMass x) :
    L.dropMass x y ≤ 0 := by
  apply sum_nonpos
  intro i _
  split
  · rename_i h
    exact le_of_not_gt fun hi => by
      have e := L.saturated hs i hi h.1
      exact Bool.false_ne_true (h.2.symm.trans e)
  exact le_rfl

/-- Propagate component membership along an unexceptional walk.
The cost bound is summed by the triangle inequality in the chosen law. -/
private lemma follow (K : (H.induce Zᶜ).ConnectedComponent) (L : Law V)
    (edge : ∀ a b : K.supp, H.Adj a.val.val b.val.val →
      L.cost (f a.val.val) (f b.val.val) ≤ 2 * d (f a.val.val) (f b.val.val))
    {x y : W} (p : H.Walk x y) (clean : ∀ z ∈ p.support, z ∈ Zᶜ)
    (start : (⟨x,clean x p.start_mem_support⟩ : ↥(Zᶜ)) ∈ K.supp) :
    (⟨y,clean y p.end_mem_support⟩ : ↥(Zᶜ)) ∈ K.supp ∧
      L.cost (f x) (f y) ≤ 2 * Signed.cost (fun a b => d (f a) (f b)) p := by
  induction p with
  | nil => exact ⟨start,by rw [L.cost_self,Signed.cost_nil,mul_zero]⟩
  | @cons x a y e p ih =>
    have tail : ∀ z ∈ p.support, z ∈ Zᶜ :=
      fun z hz => clean z (p.support_subset_support_cons e hz)
    have next : (⟨a,tail a p.start_mem_support⟩ : ↥(Zᶜ)) ∈ K.supp :=
      K.mem_supp_of_adj_mem_supp start e
    obtain ⟨last,bound⟩ := ih tail next
    refine ⟨last,(L.triangle _ (f a) _).trans ?_⟩
    rw [Signed.cost_cons,mul_add]
    exact add_le_add (edge ⟨_,start⟩ ⟨_,next⟩ e) bound

variable [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {n k : ℕ}
  {T : Decomposition G n} {b : Fin (n+1)}

/-- A short compressed walk cannot leave the core. Mathlib's support
splitting lemma bounds the distance of every visit by the total cost. -/
private lemma short_walk (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    {Z : Set (T.bag b)} (x y : T.bag b)
    (near : distance G l x.val y.val ≤ R)
    (far : ∀ z ∈ Z, R < distance G l x.val z.val) :
    ∃ p : (P.piece b).Walk x y, (∀ z ∈ p.support, z ∈ Zᶜ) ∧
      Signed.cost (Pieces.weight G l (T.bag b)) p ≤ distance G l x.val y.val := by
  obtain ⟨p,le⟩ := P.inside gc hl x y
  refine ⟨p,?_,le⟩
  intro z hz hzZ
  obtain ⟨q,r,eq⟩ := Walk.mem_support_iff_exists_append.mp hz
  rw [eq,Signed.cost_append] at le
  have h := (P.weights gc hl b).dist_le (P.connected gc hl b) q
  rw [P.intrinsic gc hl] at h
  exact (far z hzZ).not_ge (h.trans ((le_add_of_nonneg_right
    ((P.weights gc hl b).cost_nonneg r)).trans (le.trans near)))

#print axioms drop_le_zero

/-- The estimates are needed only on a cell's intersection with this
bag. The partition, scalar, and law all live on the ambient space. -/
theorem cell_bits (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    {Z : Set (T.bag b)} (core : Componentwise ((P.piece b).induce Zᶜ) β)
    (hβ : 0 < β) (hδ : 0 < δ) (hs : δ ≤ 2)
    (hu : ∀ x y, |u x - u y| ≤ 2 * distance G l x y) (hr : 0 < R)
    (diam : ∀ x ∈ C, ∀ y ∈ C, distance G l x y ≤ R)
    (far : ∀ x ∈ C, ∀ z ∈ Z, R < distance G l x z.val) :
    ∃ M : Law V, M.mass = 1 ∧
      Marked (P.piece b) Subtype.val (distance G l) C R β δ u M := by
  let d := distance G l
  by_cases nonempty : ∃ x : T.bag b, x.val ∈ C
  swap
  · exact ⟨Law.blank 1 zero_le_one,Law.blank_mass _ _,fun x hx =>
      False.elim (nonempty ⟨x,hx⟩)⟩
  obtain ⟨o,ho⟩ := nonempty
  have clean (x : T.bag b) (hx : x.val ∈ C) : x ∈ Zᶜ := by
    intro bad
    have e := far _ hx x bad
    rw [hl.dist_zero gc] at e
    exact hr.asymm e
  let H := (P.piece b).induce Zᶜ
  let K := H.connectedComponentMk ⟨o,clean o ho⟩
  let f : K.supp → V := fun v => v.val.val.val
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (Subtype.ext (Subtype.ext e))
  obtain ⟨L,mass,lo,_,edge⟩ := reweight gc hl (core K) hβ.le hδ f inj u
  -- Use the upper bound on new lengths to obtain a marking radius.
  have upper (a c : K.supp) (e : (P.piece b).Adj a.val.val c.val.val) :
      L.cost (f a) (f c) ≤ 2 * d (f a) (f c) :=
    (edge a c e).trans (max_le (hu _ _) (mul_le_mul_of_nonneg_right hs (hl.dist_nonneg gc _ _)))
  have mem (x : T.bag b) (hx : x.val ∈ C) :
      (⟨x,clean x hx⟩ : ↥(Zᶜ)) ∈ K.supp := by
    obtain ⟨p,safe,_⟩ := short_walk P gc hl o x (diam _ ho _ hx) (far _ ho)
    exact (follow (f := Subtype.val) (d := d) K L upper p safe rfl).1
  let lift (x : T.bag b) (hx : x.val ∈ C) : K.supp := ⟨⟨x,clean x hx⟩,mem x hx⟩
  have bound (x : T.bag b) (hx : x.val ∈ C) (y : T.bag b) (hy : y.val ∈ C) :
      L.cost x.val y.val ≤ 2 * d x.val y.val := by
    obtain ⟨p,safe,len⟩ := short_walk P gc hl x y (diam _ hx _ hy) (far _ hx)
    exact (follow (f := Subtype.val) (d := d) K L upper p safe (mem x hx)).2.trans
      (mul_le_mul_of_nonneg_left len (by norm_num))
  have radius (x) (hx : x ∈ T.bag b ∩ C) : L.cost x o.val ≤ 2 * R :=
    (bound ⟨x,hx.1⟩ hx.2 o ho).trans
      (mul_le_mul_of_nonneg_left (diam _ hx.2 _ ho) (by norm_num))
  obtain ⟨M,hm,hit,_⟩ := Marking.hit L R o.val hr radius
  refine ⟨M,hm,?_⟩
  intro x hx y hy
  obtain ⟨lower,higher,drop⟩ := hit _ ⟨x.property,hx⟩ _ ⟨y.property,hy⟩
  refine ⟨(mul_le_mul_of_nonneg_left (lo (lift x hx) (lift y hy)) (by positivity)).trans lower,
    higher.trans ?_,?_⟩
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 2 * R)).mpr
    rw [mul_left_comm,div_mul_cancel₀ _ hr.ne']
    exact bound _ hx _ hy
  intro e steep
  apply drop.trans
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply drop_le_zero
  have hm' : L.oneMass y.val - L.oneMass x.val = u y.val - u x.val :=
    mass (lift y hy) (lift x hx)
  rw [hm']
  apply (edge (lift x hx) (lift y hy) e).trans
  have pos := (mul_nonneg hδ.le (hl.dist_nonneg gc x.val y.val)).trans steep
  apply max_le _ steep
  change |u x.val - u y.val| ≤ _
  rw [abs_sub_comm,abs_of_nonneg pos]

#print axioms cell_bits
end GNRS.Assembly.Core
