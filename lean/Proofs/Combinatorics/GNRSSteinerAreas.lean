import Proofs.Combinatorics.GNRSSteinerWalk

/-!
# Intrinsic walks in a region

We prepare the buffered construction of Chang, Conroy, Le, Milenković,
Solomon and Than, arXiv:2308.00555, §§3–4. All walk costs here use the
actual edge lengths. No reduction to shortest endpoint distances is
needed, and the host graph may be disconnected.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {S T : Set V} {x y z : V} {p : G.Walk x y} {q : G.Walk y z}

theorem Inside.left (h : Inside S p) : x ∈ S := h _ p.start_mem_support
theorem Inside.right (h : Inside S p) : y ∈ S := h _ p.end_mem_support

theorem Inside.mono (h : Inside S p) (sub : S ⊆ T) : Inside T p := fun _ a => sub (h _ a)

theorem Inside.reverse (h : Inside S p) : Inside S p.reverse := by simpa [Inside] using h

theorem Inside.append (h : Inside S p) (h' : Inside S q) : Inside S (p.append q) := by
  intro v hv
  rw [Walk.mem_support_append_iff] at hv
  exact hv.elim (h _) (h' _)

theorem Inside.prefix (h : Inside S (p.append q)) : Inside S p :=
  fun _ a => h _ (Walk.support_subset_support_append_left _ _ a)

theorem Inside.suffix (h : Inside S (p.append q)) : Inside S q :=
  fun _ a => h _ (Walk.support_subset_support_append_right _ _ a)

theorem Inside.cons (e : G.Adj x y) (h : Inside S q) (hx : x ∈ S) :
    Inside S (.cons e q) := by simpa [Inside, hx] using h

theorem inside_nil (G : SimpleGraph V) (hx : x ∈ S) : Inside S (.nil : G.Walk x x) := by
  simpa [Inside] using hx

/-- A vertex subset in which any two points can be joined. -/
def Area (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ p : G.Walk x y, Inside S p

theorem Area.connected (h : Area G S) (hs : S.Nonempty) : (G.induce S).Connected := by
  refine { preconnected := ?_, nonempty := hs.to_subtype }
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨p, hp⟩ := h x hx y hy
  exact (p.induce S hp).reachable

theorem area_of_hub (x : V) (h : ∀ z ∈ S, ∃ p : G.Walk z x, Inside S p) : Area G S := by
  intro a ha b hb
  obtain ⟨p, hp⟩ := h a ha
  obtain ⟨q, hq⟩ := h b hb
  exact ⟨_, hp.append hq.reverse⟩

/-- The part of `S` reachable from `x`. -/
def region (G : SimpleGraph V) (S : Set V) (x : V) : Set V :=
  {y | ∃ p : G.Walk x y, Inside S p}

theorem region_self (G : SimpleGraph V) (hx : x ∈ S) : x ∈ region G S x :=
  ⟨_, inside_nil G hx⟩

theorem region_sub (G : SimpleGraph V) (S : Set V) (x : V) : region G S x ⊆ S := by
  rintro _ ⟨p, hp⟩
  exact hp.right

theorem Inside.region (h : Inside S p) : Inside (Steiner.region G S x) p := by
  intro v hv
  obtain ⟨a, b, rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
  exact ⟨a, h.prefix⟩

theorem region_area (G : SimpleGraph V) (S : Set V) (x : V) : Area G (region G S x) := by
  apply area_of_hub x
  rintro _ ⟨p, hp⟩
  exact ⟨_, hp.region.reverse⟩

theorem region_adj (hv : y ∈ region G S x) (e : G.Adj y z) (hz : z ∈ S) :
    z ∈ region G S x := by
  obtain ⟨p, hp⟩ := hv
  exact ⟨_, hp.append ((inside_nil G hz).cons e hp.right)⟩

/-- Costs on the induced graph. Values at vertices outside the set
are arbitrary. -/
structure Intrinsic (G : SimpleGraph V) (l : V → V → ℝ) (S : Set V) where
  d : V → V → ℝ
  geodesic : ∀ x ∈ S, ∀ y ∈ S, ∃ p : G.Walk x y, Inside S p ∧ Signed.cost l p = d x y
  minimal : ∀ x y (p : G.Walk x y), Inside S p → d x y ≤ Signed.cost l p

/-- Project an induced walk without changing the cost. -/
theorem project_induced (l : V → V → ℝ) {a b : S} (p : (G.induce S).Walk a b) :
    ∃ q : G.Walk a b, Inside S q ∧
      Signed.cost l q = Signed.cost (fun v w : S => l v w) p := by
  induction p with
  | @nil a => exact ⟨_, inside_nil G a.property, rfl⟩
  | @cons a b z e p ih =>
    obtain ⟨q, hq, eq⟩ := ih
    have e' : G.Adj a.val b.val := e
    exact ⟨.cons e' q, hq.cons e' a.property, congrArg (l a b + ·) eq⟩

theorem cost_induce (l : V → V → ℝ) (h : Inside S p) :
    Signed.cost (fun a b : S => l a b) (p.induce S h) = Signed.cost l p := by
  induction p with
  | nil => rfl
  | @cons a b z e p ih =>
    have hp : Inside S p := fun _ hv => h _ (p.support_subset_support_cons e hv)
    exact congrArg (l a b + ·) (ih hp)

/-- Use the finite-graph minimum theorem on the induced graph. -/
theorem Area.intrinsic [Fintype V] (hl : Lengths G l) (h : Area G S) (hs : S.Nonempty) :
    Nonempty (Intrinsic G l S) := by
  let l' := fun a b : S => l a b
  have hl' : Lengths (G.induce S) l' := ⟨fun _ _ e => hl.pos _ _ e, fun _ _ e => hl.symm _ _ e⟩
  have hc := h.connected hs
  let d := fun x y => if hx : x ∈ S then
    if hy : y ∈ S then distance (G.induce S) l' ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0
  refine ⟨d, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨p, hp⟩ := hl'.shortest hc ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨q, hq, eq⟩ := project_induced l p
    exact ⟨q, hq, eq.trans (by simp only [d, dite_eq_left hx, dite_eq_left hy, distance_eq hp]; rfl)⟩
  · intro x y p hp
    simp only [d, dite_eq_left hp.left, dite_eq_left hp.right]
    exact (hl'.dist_le hc (p.induce S hp)).trans_eq (cost_induce l hp)

#print axioms Inside.left
#print axioms Inside.right
#print axioms Inside.mono
#print axioms Inside.reverse
#print axioms Inside.append
#print axioms Inside.prefix
#print axioms Inside.suffix
#print axioms Inside.cons
#print axioms inside_nil
#print axioms Area.connected
#print axioms area_of_hub
#print axioms region_self
#print axioms region_sub
#print axioms Inside.region
#print axioms region_area
#print axioms region_adj
#print axioms project_induced
#print axioms cost_induce
#print axioms Area.intrinsic

end GNRS.Steiner
