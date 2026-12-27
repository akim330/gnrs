import Proofs.Combinatorics.GNRSVortexCore
import Proofs.Combinatorics.GNRSVortexSphere

/-!
# Isolated vortex vertices after the cut

On the complement of the deleted vertices take only the ordinary
base edges. Every vertex outside the base is isolated in this graph.
Such vertices may be added to the region in `Vortex.Clean` because
every one of the four vertices of an alternating obstruction would
have an incident base edge.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Steiner

variable {V P : Type*} {F G : SimpleGraph V} {Y T Z : Set V} {π : T → P}
  {n : ℕ} {pos : V → Fin (n+1)}

/-- The position of an isolated vertex cannot participate in an
alternating pair of nontrivial connections. -/
lemma Clean.isolated (h : Clean F T pos)
    (hit : ∀ x ∈ Z, ∀ y, F.Adj x y → x ∈ T) : Clean F Z pos := by
  intro a ha b hb c hc d hd ab bc cd A C ca cc dis aA cA bC dC
  have terminal {x y : V} {S : Set V} (conn : (F.induce S).Connected)
      (hx : x ∈ S) (hy : y ∈ S) (hz : x ∈ Z) (ne : x ≠ y) : x ∈ T := by
    obtain ⟨v, e⟩ := (conn ⟨x, hx⟩ ⟨y, hy⟩).nonempty_neighborSet_left
      (fun e => ne (congrArg Subtype.val e))
    exact hit x hz v e
  have ac : a ≠ c := fun e => (ab.trans bc).ne (congrArg pos e)
  have bd : b ≠ d := fun e => (bc.trans cd).ne (congrArg pos e)
  exact h a (terminal ca aA cA ha ac) b (terminal cc bC dC hb bd)
    c (terminal ca cA aA hc ac.symm) d (terminal cc dC bC hd bd.symm)
    ab bc cd A C ca cc dis aA cA bC dC

/-- Remaining vortex region, including every isolated vortex
interior vertex. -/
def region (Y T Z : Set V) : Set ↥(Zᶜ) := {x | x.val ∉ Y ∨ x.val ∈ T}

/-- At a surviving region vertex incident with a base edge the
vertex must be a genuine old perimeter index. -/
lemma incident {x y : ↥(Zᶜ)} (hx : x ∈ region Y T Z)
    (e : ((internal F Y).induce Zᶜ).Adj x y) : x.val ∈ T :=
  Or.resolve_left hx (fun h => h e.2.1)

/-- After deletion, every edge not in the surviving base still
belongs to the remaining region. -/
theorem Parts.remainder (C : Parts G F Y T π) (Z : Set V) :
    Base (G.induce Zᶜ) (region Y T Z) ((internal F Y).induce Zᶜ) where
  sub := fun _ _ e => C.sub e.1
  cover := by
    intro x y e
    rcases C.edge x y e with ⟨hx, hy, h⟩ | ⟨_, hx, hy⟩
    · exact .inl ⟨h, hx, hy⟩
    · exact .inr ⟨or_iff_not_imp_left.mpr (fun h => hx (not_not.mp h)),
        or_iff_not_imp_left.mpr (fun h => hy (not_not.mp h))⟩

/-- The geometric order obstruction only needs to be checked for
the surviving terminals themselves. -/
lemma remaining_clean {pos : ↥(Zᶜ) → Fin (n+1)}
    (h : Clean ((internal F Y).induce Zᶜ) {x | x.val ∈ T} pos) :
    Clean ((internal F Y).induce Zᶜ) (region Y T Z) pos :=
  h.isolated (fun _ hx _ e => incident hx e)

#print axioms Clean.isolated
#print axioms incident
#print axioms Parts.remainder
#print axioms remaining_clean

end GNRS.Vortex
