import Proofs.Combinatorics.GNRSFinishBase

/-!
# The central piece of a system with no crooked cell

Move the rim of each cell, one after another, to the outermost usable
circuit of its channel. Moving one rim leaves every other cell
unchanged. In the end the absence of a crooked transaction in each
cell is exactly the hypothesis under which the whole system can be
compressed to one admissible piece.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Function

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {S Z : Set V} {q m t K : ℕ}

/-- Either the cell already has no crooked transaction at its rim, or
it has a channel at whose outermost usable circuit there is none. -/
def Calm (E : SimpleGraph V) (T Z : Set V) (M : List V) (K : ℕ) : Prop :=
  ¬ Ear.Crooked E T M.get K ∨
    ∃ (n d : ℕ) (a : Active E T Z M n d), 2 ≤ d ∧ ¬ a.Turbulent K

/-- Move the rims in the set J. All other cells are unchanged. -/
theorem settle (J : Finset (Fin q)) :
    ∀ {S : Set V} {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
      (A : Surface S (Set.range f) m),
      Surface.System G Z A cell net → Faithful G Z cell net → NoBiclique G Z t →
      Supported G (unionCells S cell ∪ Z) →
      (∀ i, Calm (net i) (cell i) Z (f i) K) →
      (∀ i ∉ J, ¬ Ear.Crooked (net i) (cell i) (f i).get K) →
      ∃ (S' : Set V) (f' : Fin q → List V) (cell' : Fin q → Set V) (net' : Fin q → SimpleGraph V)
        (B : Surface S' (Set.range f') m), S ⊆ S' ∧ Surface.System G Z B cell' net' ∧
        ∀ i, ¬ Ear.Crooked (net' i) (cell' i) (f' i).get K := by
  induction J using Finset.induction_on with
  | empty =>
    intro S f cell net A sys _ _ _ _ done
    exact ⟨S,f,cell,net,A,Set.Subset.rfl,sys,fun i => done i (by simp)⟩
  | insert k J new ih =>
    intro S f cell net A sys ok no sup calm done
    rcases calm k with quiet | ⟨n,d,a,hd,quiet⟩
    · refine ih A sys ok no sup calm fun i hi => ?_
      by_cases e : i = k
      · exact e ▸ quiet
      exact done i (by simp [e,hi])
    obtain ⟨D,c⟩ := a.cuts
    obtain ⟨h,o⟩ := c.nest.orient (d-1) (by omega) (by omega)
    obtain ⟨B,sys',ok',no',sup',_⟩ := a.slide h c (by omega) (by omega) sys ok no sup
    -- The hypothesis on the cell is precisely quietness at the new rim.
    have new : ¬ Ear.Crooked h.rest (cell k ∩ h.society) (a.U.wheel (d-1)).rim.get K :=
      fun w => quiet ⟨D,c,h,o,w⟩
    obtain ⟨S',f',cell',net',B',sub,rest⟩ := ih B sys' ok' no' sup'
      (by
        intro i
        by_cases e : i = k
        · subst e
          rw [update_self,update_self,update_self]
          exact .inl new
        rw [update_of_ne e,update_of_ne e,update_of_ne e]
        exact calm i)
      (by
        intro i hi
        by_cases e : i = k
        · subst e
          rw [update_self,update_self,update_self]
          exact new
        rw [update_of_ne e,update_of_ne e,update_of_ne e]
        exact done i (by simp [e,hi]))
    exact ⟨S',f',cell',net',B',Set.subset_union_left.trans sub,rest⟩

/-- A system with calm cells has a central piece containing its surface. -/
theorem central_of_calm {g a γ p : ℕ} {f : Fin q → List V} {cell : Fin q → Set V}
    {net : Fin q → SimpleGraph V} (A : Surface S (Set.range f) (γ+q))
    (sys : Surface.System G Z A cell net) (ok : Faithful G Z cell net) (no : NoBiclique G Z t)
    (sup : Supported G (unionCells S cell ∪ Z)) (big : 4 ≤ K)
    (calm : ∀ i, Calm (net i) (cell i) Z (f i) K)
    (apex : Z.ncard ≤ a) (poles : q ≤ max 1 p) (genus : γ ≤ g) :
    Central G S a g p (8*K+10) := by
  obtain ⟨S',f',cell',net',B,sub,sys',done⟩ :=
    settle Finset.univ A sys ok no sup calm (by simp)
  obtain ⟨C,F,keep,rest⟩ := sys'.central apex poles genus big done
  exact ⟨C,F,(sub.trans Set.subset_union_left).trans keep,rest⟩

#print axioms Calm
#print axioms settle
#print axioms central_of_calm

end GNRS.Tiles
