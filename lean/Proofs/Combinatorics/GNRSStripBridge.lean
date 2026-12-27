import Proofs.Combinatorics.GNRSStripJoint
import Proofs.Combinatorics.GNRSStripRestricted

/-!
# The strip used to join two active holes

The result is a patch in the actual residual graph of the two
active cuts. It retains all middle traces in the search graph,
and no deletion touches the last prescribed rows or indeed any
subsequent closed disk. The two original rim orders are stated
in the convention used by handle insertion.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
    {Z K R J S D X Y : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y : V}


namespace ThreeCuts

variable {q r' t w p : ℕ} {f : Fin k → Fin n} {g : Fin k → Fin n'}
    (b : ThreeCuts G Z K R D₀ U a c q)
    (b' : ThreeCuts G Z J S D₁ T a' c' q)


/-- Every later oriented disk, in the original channel coordinates,
is disjoint from the new exceptional vertices. -/
def Sheltered (_b : ThreeCuts G Z K R D₀ U a c q) (D : Set V) (r : ℕ) :=
  ∀ t, c-r ≤ t → a+t ≤ d →
    ∀ h : Halo G Z K R D₀ (U.wheel (a+t)).rim, Oriented U (a+t) h → Disjoint h.core D

lemma sheltered {e : U.Available H a (c+q)} {s : Survey e.channel X K 1 c}
    {M : Belt H X p w (2*q+1) q} {v j : ℕ} {W : Blocks w j} {D : Finset V} {i : Fin j}
    (eq : s.openSide = fun t => Nest.gap G Z K R D₀ U (a+t))
    (dry : Dry s M W D i r v) : b.Sheltered (M.pay W D i) r := by
  have lo := dry.low
  have hi := dry.space
  have depth := b.depth
  obtain ⟨l,o⟩ := b.nest.orient (a+v) (by omega) (by omega)
  have clear := o.protected_core eq dry
  intro t low td h u
  exact clear.mono_left ((u.strict b.nest o (by omega) (by omega) td).trans Set.sdiff_subset)

lemma active_clear (h : b.Sheltered D r) : Disjoint b.active.core D :=
  h c (Nat.sub_le _ _) (by have := b.depth; omega) b.active b.mid

lemma agrees : Agrees (b.host ⊓ b'.host) (b.active.rest ⊓ b'.active.rest)
    (b.active.society ∩ b'.active.society) := by
  intro x hx y hy
  exact ⟨fun e => ⟨b.active.local_edge b.test e.1 hx.1 hy.1,
      b'.active.local_edge b'.test e.2 hx.2 hy.2⟩,
    fun e => ⟨b.active.admitted b.test e.1,b'.active.admitted b'.test e.2⟩⟩

/-- The geometric output contains both the insertion in the graph
of the active societies and the original marked strip. -/
structure Bridge (b : ThreeCuts G Z K R D₀ U a c q)
    (b' : ThreeCuts G Z J S D₁ T a' c' q) (p t w r r' : ℕ) where
  deleted : Finset V
  small : deleted.card ≤ 2*Mesh.jumpCost p
  first : b.Sheltered deleted r
  second : b'.Sheltered deleted r'
  corners : Corners V
  keep : Set V
  patch : Set V
  left : List V
  right : List V
  faces : Set (List V)
  insert : Insert (b.active.rest ⊓ b'.active.rest)
    (b.active.society ∩ b'.active.society)
    (nodes (U.wheel (a+c)).rim ∪ nodes (T.wheel (a'+c')).rim)
    deleted corners keep patch left right faces
  orders : ∃ M N, Depth.Surface.Same (U.wheel (a+c)).rim
      (Depth.Strip.two corners.a corners.U corners.b M) ∧
    Depth.Surface.Same (T.wheel (a'+c')).rim
      (Depth.Strip.two corners.c corners.O corners.r N) ∧
    0 < M.length ∧ 0 < N.length
  marked : ∃ (M : Belt (b.host ⊓ b'.host) (b.active.society ∩ b'.active.society) p w (2*q+1) q)
    (m : Marks M (nodes (U.wheel (a+c)).rim ∪ nodes (T.wheel (a'+c')).rim)),
    ∃ l x y, Chosen m t l x y deleted corners keep patch left right faces

#print axioms Sheltered
#print axioms sheltered
#print axioms active_clear
#print axioms agrees
#print axioms Bridge
end ThreeCuts
end GNRS.Flat
