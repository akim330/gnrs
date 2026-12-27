import Proofs.Combinatorics.GNRSStripHandle

/-!
# Separating the two remnant cells or completing the handle

Use k gate columns on each collar, choosing k above the quadratic
order threshold for the required strip width. In the low case
there is an essential separator of size less than k outside both
closed gate disks. Otherwise the two holes at the later active
cuts can be joined by the marked disk patch.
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


/-- This is on the gate cuts. In particular all later collars
remain available in the separated cells. -/
structure Division (b : ThreeCuts G Z K R D₀ U a c q)
    (b' : ThreeCuts G Z J S D₁ T a' c' q)
    (f : Fin k → Fin n) (g : Fin k → Fin n') (D : Set V) : Prop extends
    Divider (b.gate.rest ⊓ b'.gate.rest) (nodes (U.wheel a).rim) (nodes (T.wheel a').rim)
      (U.outgoing a f) (T.outgoing a' g) D k where
  outside : Disjoint D (b.gate.core ∪ b'.gate.core ∪ Z)

theorem split (dis : Disjoint K J)
    (inj : Function.Injective f) (inj' : Function.Injective g)
    (hk : 0 < k) (ka : k < a) (ka' : k < a') :
    (∃ D, b.Division b' f g D) ∨ b.linked b' f g := by
  obtain ⟨l,h⟩ := b.gate.joint b'.gate dis
  obtain many|⟨D,div⟩ := b.low.gates_or_divider b.nest b'.nest b'.low dis l h
    inj inj' hk ka ka' b.large b'.large
  · exact .inr many
  exact .inl ⟨D,div,Halo.far_both l h div
    (U.outgoing_sub b.large f) (T.outgoing_sub b'.large g)⟩

theorem alternative (dis : Disjoint K J)
    (inj : Function.Injective f) (inj' : Function.Injective g)
    (ka : k < a) (ka' : k < a')
    (room : 6*p+3 ≤ q) (hw : 0 < w) (large : (w-1)*(w-1) < k)
    (wide : guardedWidth p t ≤ w)
    (deep : 1+2*Mesh.jumpCost p+3+r ≤ c) (deep' : 1+2*Mesh.jumpCost p+3+r' ≤ c')
    (no : ¬ Problem.Minor (completeGraph (Fin p)) (b.host ⊓ b'.host)) :
    (∃ D, b.Division b' f g D) ∨ Nonempty (b.Bridge b' p t w r r') :=
  (b.split b' dis inj inj' ((Nat.zero_le _).trans_lt large) ka ka').imp_right
    fun link => b.bridge_of_linked b' dis link room hw large wide deep deep' no

/-- The exclusion used by the surface induction suffices for
the clique tests in the joint host. -/
theorem biclique (dis : Disjoint K J)
    (inj : Function.Injective f) (inj' : Function.Injective g)
    (ka : k < a) (ka' : k < a')
    (room : 6*(p+p)+3 ≤ q) (hw : 0 < w) (large : (w-1)*(w-1) < k)
    (wide : guardedWidth (p+p) t ≤ w)
    (deep : 1+2*Mesh.jumpCost (p+p)+3+r ≤ c)
    (deep' : 1+2*Mesh.jumpCost (p+p)+3+r' ≤ c')
    (no : Depth.Surface.NoBiclique G Z p) :
    (∃ D, b.Division b' f g D) ∨ Nonempty (b.Bridge b' (p+p) t w r r') :=
  b.alternative b' dis inj inj' ka ka' room hw large wide deep deep' (b.no_clique b' no)

#print axioms Division
#print axioms split
#print axioms alternative
#print axioms biclique
end ThreeCuts
end GNRS.Flat
