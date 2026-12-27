import Proofs.Combinatorics.GNRSDepthTrim

/-!
# The small-bag torso of a bounded-depth society

The linear order controls the adhesion, while a region meeting the
rest only in a single bag can have arbitrarily many vertices. For
example, attaching a large clique only at one rim vertex introduces
no paths between distinct rim segments. Such a region is returned
as a child of bounded attachment size. All edges on the retained
part and all required consecutive occurrences are certified here.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


/-- The retained vertices, ordered bags, and locations of the
remaining components. The slot function is total so that no choice
of subtype proof is needed at an endpoint of an edge. -/
structure Torso (G : SimpleGraph V) (rim : Fin n → V) (k : ℕ) where
  T : Set V
  bag : Fin n → Set V
  slot : V → Fin n
  sub : ∀ i, bag i ⊆ T
  site : ∀ i, rim i ∈ bag i
  small : ∀ i, (bag i).ncard ≤ 2 * (k-1) + 1
  cover : ∀ x ∈ T, x ∈ bag (slot x)
  interval : ∀ ⦃i b j⦄, i ≤ b → b ≤ j → ∀ ⦃x⦄, x ∈ bag i → x ∈ bag j → x ∈ bag b
  adhesion : ∀ ⦃i j⦄, i < j → (bag i ∩ bag j).ncard < k
  edge : ∀ ⦃x y⦄, x ∈ T → y ∈ T → G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i
  same : ∀ ⦃x y⦄, x ∉ T → y ∉ T → G.Adj x y → slot x = slot y
  attach : ∀ ⦃x y⦄, x ∉ T → y ∈ T → G.Adj x y → y ∈ bag (slot x)

/-- The large pieces omitted by `trimmed` meet the remaining graph
only in bags with two small adhesions and one rim point. -/
def Sequence.torso [Finite V] (U : Sequence G rim k) : Torso G rim k where
  T := U.core
  bag := U.bag
  slot := U.slot
  sub _ := Set.inter_subset_left
  site := U.kept
  small := U.width
  cover _ := U.inside
  interval _ _ _ ib bj _ := U.contiguous ib bj
  adhesion i j ij :=
    (Set.ncard_le_ncard (show U.bag i ∩ U.bag j ⊆ U.raw i ∩ U.raw j from
      fun _ hx => ⟨hx.1.2,hx.2.2⟩)).trans_lt (U.adhesion ij)
  edge _ _ := U.carried
  same _ _ := U.same
  attach _ _ := U.attach

/-- Version needing only the individual separations. -/
theorem Separable.decompose [Finite V] (h : Separable G rim k)
    (hn : 0 < n) (hk : 0 < k) : Nonempty (Torso G rim k) :=
  (h.sequence hn hk).map Sequence.torso

/-- The disjoint-path input is used only for the passage to individual
separations. No injectivity assumption on the ordered rim is needed. -/
theorem decompose [Fintype V] (menger : Menger.{u})
    (hn : 0 < n) (hk : 0 < k) (bounded : Bounded G rim k) :
    Nonempty (Torso G rim k) := (bounded.separable menger).decompose hn hk

#print axioms Torso
#print axioms Sequence.torso
#print axioms Separable.decompose
#print axioms decompose

end GNRS.Depth
