import Proofs.Combinatorics.GNRSVortexData
import Mathlib.Data.Set.Card

/-!
# Preserving marked branch sets while contracting the base

For the excluded-clique bound in the one-vortex step, an assignment
must keep each marked branch's labels in that branch. Begin with
exactly the terminals assigned. Each new vertex inherits the label
of a neighbor along a base edge, preserving a connected path within
its fiber and the marked branch condition.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex
open SimpleGraph Problem Steiner

variable {V I : Type*} {F : SimpleGraph V} {Z U : Set V}
  {A : I → Set V} {f : V → Z} {x y : V}

/-- `U` is the set of currently unassigned vertices. A vertex already
assigned within any marked branch must have its terminal there. -/
structure Guarded (F : SimpleGraph V) (Z : Set V) (A : I → Set V) (U : Set V)
    (f : V → Z) : Prop extends Labeled F Z U f where
  keep : ∀ i x, x ∈ A i → x ∉ U → (f x : V) ∈ A i

namespace Guarded

/-- Use a fixed fallback label on the unassigned vertices. -/
theorem start (F : SimpleGraph V) (A : I → Set V) (hz : Z.Nonempty) :
    ∃ f : V → Z, Guarded F Z A Zᶜ f := by
  obtain ⟨z, hz⟩ := hz
  let f (v : V) : Z := if h : v ∈ Z then ⟨v, h⟩ else ⟨z, hz⟩
  have hf (v : V) (hv : v ∉ Zᶜ) : (f v : V) = v := by
    rw [show f v = ⟨v, not_not.mp hv⟩ from dite_eq_left (not_not.mp hv)]
  refine ⟨f, ⟨fun a => ⟨not_not.mpr a.property,
    Subtype.ext (hf _ (not_not.mpr a.property))⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [hf x hx]
    refine ⟨.nil, ?_⟩
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨hx, rfl⟩
  · intro i x hi hx
    rw [hf x hx]
    exact hi

variable (H : Guarded F Z A U f)

include H

lemma outside (hx : x ∈ U) : x ∉ Z :=
  fun hz => (H.fixed ⟨x, hz⟩).1 hx

/-- The new vertex is admitted only when each branch containing
it also contains the already labeled neighbor. -/
theorem attach (hx : x ∈ U) (hy : y ∉ U) (e : F.Adj x y)
    (safe : ∀ i, x ∈ A i → y ∈ A i) :
    ∃ g : V → Z, Guarded F Z A (U \ {x}) g := by
  let g := Function.update f x (f y)
  have old (z : V) (hz : z ∉ U) : g z = f z :=
    Function.update_of_ne (fun h : z = x => hz (h.symm ▸ hx)) _ _
  have fresh : g x = f y := Function.update_self _ _ _
  have off (z : V) (hz : z ∉ U) : z ∉ U \ {x} := fun h => hz h.1
  have reuse (z : V) (hz : z ∉ U) :
      ∃ p : F.Walk z (f z), Inside {v | v ∉ U \ {x} ∧ g v = f z} p := by
    obtain ⟨p, hp⟩ := H.path z hz
    exact ⟨p, fun v hv => ⟨off _ (hp v hv).1,
      (old _ (hp v hv).1).trans (hp v hv).2⟩⟩
  refine ⟨g, ⟨fun z => ⟨off _ (H.fixed z).1,
    (old _ (H.fixed z).1).trans (H.fixed z).2⟩, ?_⟩, ?_⟩
  · intro v hv
    by_cases he : v = x
    · subst v
      obtain ⟨p, hp⟩ := reuse y hy
      rw [fresh]
      refine ⟨p.cons e, ?_⟩
      intro w hw
      rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨hv, fresh⟩
      · exact hp w hw
    · have hu : v ∉ U := fun h => hv ⟨h, he⟩
      rw [old v hu]
      exact reuse v hu
  · intro i v hi hv
    by_cases he : v = x
    · subst v
      rw [fresh]
      exact H.keep i y (safe _ hi) hy
    · have hu : v ∉ U := fun h => hv ⟨h, he⟩
      rw [old v hu]
      exact H.keep i v hi hu

#print axioms start
#print axioms outside
#print axioms attach

end Guarded
end GNRS.Vortex
