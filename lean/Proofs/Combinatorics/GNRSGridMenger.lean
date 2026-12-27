module

public import Proofs.Combinatorics.GNRSGridInterfaces
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Sum

/-!
# Finite vertex Menger by a matching on two copies of an enlarged graph

Add `k` auxiliary vertices to the vertex set. In a permutation of
the enlarged set, require each auxiliary vertex to point to `S` and
to be reached from `T`. A graph vertex may point to itself or to a
neighbor. Hall's condition follows by interpreting a deficient set of
vertices as one side of a separation of order less than `k`.

The intervals between consecutive auxiliary vertices in the permutation
cycles give disjoint walks from `S` to `T`. The same graph vertex can be
both the first and the last of one such interval. In particular no
disjointness assumption on `S` and `T` is needed.
-/

@[expose] public section

noncomputable section
namespace GNRS.Grid
open SimpleGraph Finset
open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V} {S T : Set V} {k : ℕ}

namespace Menger

/-- Allowed arrows in the enlarged set. A fixed point permits a
vertex to remain unused. No auxiliary-to-auxiliary arrow is allowed. -/
private def allowed (G : SimpleGraph V) (S T : Set V) :
    (V ⊕ Fin k) → (V ⊕ Fin k) → Prop
  | .inl x, .inl y => x = y ∨ G.Adj x y
  | .inl x, .inr _ => x ∈ T
  | .inr _, .inl y => y ∈ S
  | .inr _, .inr _ => False

/-- If some auxiliary vertex in `U` is missing from the allowed
successors `W`, then the graph vertices of `U` miss `T`. The graph
vertices of `W` outside `U` form a separator of size at least `k`. -/
private lemma matching [Fintype V]
    (cut : ∀ A B, Separation G A B → S ⊆ A → T ⊆ B → k ≤ (A ∩ B).ncard) :
    ∃ f : V ⊕ Fin k → V ⊕ Fin k, Function.Injective f ∧
      ∀ x, allowed G S T x (f x) := by
  let N (x : V ⊕ Fin k) := univ.filter (allowed G S T x)
  suffices hall : ∀ U, #U ≤ #(U.biUnion N) by
    obtain ⟨f,inj,legal⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    exact ⟨f,inj,fun x => (mem_filter.mp (legal x)).2⟩
  intro U
  let W := U.biUnion N
  have add {x y} (hx : x ∈ U) (edge : allowed G S T x y) : y ∈ W :=
    mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,edge⟩⟩
  have sub : U.toLeft ⊆ W.toLeft := fun _ hx =>
    mem_toLeft.mpr (add (mem_toLeft.mp hx) (Or.inl rfl))
  change #U ≤ #W
  rw [← card_toLeft_add_card_toRight (u := U),← card_toLeft_add_card_toRight (u := W)]
  by_cases aux : U.toRight ⊆ W.toRight
  · exact Nat.add_le_add (card_le_card sub) (card_le_card aux)
  obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp aux
  have sep : Separation G (W.toLeft : Set V) (U.toLeft : Set V)ᶜ := by
    constructor
    · apply Set.eq_univ_of_forall
      intro x
      by_cases hx : x ∈ U.toLeft
      · exact Or.inl (sub hx)
      · exact Or.inr hx
    intro x hx y hy edge
    have hu : x ∈ U.toLeft := Classical.byContradiction hx.2
    exact hy.2 (mem_toLeft.mpr (add (mem_toLeft.mp hu) (Or.inr edge)))
  have source : S ⊆ (W.toLeft : Set V) := fun _ hx =>
    mem_toLeft.mpr (add (mem_toRight.mp hi) hx)
  have target : T ⊆ (U.toLeft : Set V)ᶜ := fun _ hx hu =>
    miss (mem_toRight.mpr (add (mem_toLeft.mp hu) hx))
  have large := cut _ _ sep source target
  change k ≤ ((W.toLeft : Set V) \ (U.toLeft : Set V)).ncard at large
  rw [Set.ncard_sdiff (coe_subset.mpr sub),Set.ncard_coe_finset,Set.ncard_coe_finset] at large
  have small := card_le_univ U.toRight
  rw [Fintype.card_fin] at small
  have := card_le_card sub
  omega

variable {f : V ⊕ Fin k → V ⊕ Fin k} {i j : Fin k} {x : V}

/-- The segment of a permutation cycle following `i`, stopping
before the next auxiliary vertex. -/
private inductive Segment (f : V ⊕ Fin k → V ⊕ Fin k) (i : Fin k) : V → Prop
  | first {x : V} : f (.inr i) = .inl x → Segment f i x
  | step {x y : V} : Segment f i x → f (.inl x) = .inl y → Segment f i y

/-- Recover the initial auxiliary vertex by comparing predecessors,
one arrow at a time. An initial arrow and a later arrow cannot agree. -/
private lemma unique (inj : Function.Injective f) (a : Segment f i x)
    (b : Segment f j x) : i = j := by
  induction a with
  | first h =>
    cases b with
    | first g => exact Sum.inr.inj (inj (h.trans g.symm))
    | step _ g => cases inj (h.trans g.symm)
  | step _ h ih =>
    cases b with
    | first g => cases inj (h.trans g.symm)
    | step prev g =>
      have eq := Sum.inl.inj (inj (h.trans g.symm))
      exact ih (eq.symm ▸ prev)

/-- A segment must reach a target. Otherwise its graph vertices
form a finite forward-invariant set. An injection on that set is
surjective, contradicting the outside predecessor of the first vertex. -/
private lemma reaches [Fintype V] (inj : Function.Injective f)
    (legal : ∀ v, allowed G S T v (f v)) (i : Fin k) :
    ∃ x, Segment f i x ∧ x ∈ T := by
  obtain ⟨a,ha⟩ : ∃ a, f (.inr i) = .inl a := by
    cases eq : f (.inr i) with
    | inl a => exact ⟨a,rfl⟩
    | inr j =>
      have h := legal (.inr i)
      rw [eq] at h
      exact False.elim h
  by_contra none
  let W : Set (V ⊕ Fin k) := {z | ∃ x, Segment f i x ∧ z = .inl x}
  have stable : Set.MapsTo f W W := by
    rintro _ ⟨x,hx,rfl⟩
    cases eq : f (.inl x) with
    | inl y => exact ⟨y,.step hx eq,rfl⟩
    | inr j =>
      have h := legal (.inl x)
      rw [eq] at h
      exact (none ⟨x,hx,h⟩).elim
  let g : W → W := fun z => ⟨f z,stable z.property⟩
  have ginj : Function.Injective g := fun _ _ h =>
    Subtype.ext (inj (congrArg Subtype.val h))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective ginj ⟨.inl a,a,.first ha,rfl⟩
  have eq : z.val = .inr i := inj ((congrArg Subtype.val hz).trans ha.symm)
  obtain ⟨x,_,he⟩ := z.property
  cases eq.symm.trans he

/-- Realize the segment down to `x` by a walk supported on that
segment. Self-arrows need no graph edge. -/
private lemma walk (legal : ∀ v, allowed G S T v (f v)) (hx : Segment f i x) :
    ∃ a, ∃ p : G.Walk a x, a ∈ S ∧ ∀ z ∈ p.support, Segment f i z := by
  induction hx with
  | @first a ha =>
    have h := legal (.inr i)
    rw [ha] at h
    refine ⟨a,.nil,h,?_⟩
    simpa using (show Segment f i a from .first ha)
  | @step x y hx eq ih =>
    have h := legal (.inl x)
    rw [eq] at h
    change x = y ∨ G.Adj x y at h
    rcases h with rfl | edge
    · exact ih
    obtain ⟨a,p,hs,mem⟩ := ih
    refine ⟨a,p.concat edge,hs,?_⟩
    intro z hz
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact mem z hz
    · exact .step hx eq

end Menger

open Menger in
/-- Finite vertex Menger, allowing overlapping terminal sets,
trivial paths, empty sets and zero requested paths. -/
theorem menger : Menger.{u} := by
  intro V fin G S T k cut
  obtain ⟨f,inj,legal⟩ := matching cut
  choose b seg target using reaches inj legal
  choose a p src mem using fun i => walk legal (seg i)
  refine ⟨a,b,fun i => (p i).bypass,fun i => ⟨src i,target i,(p i).bypass_isPath⟩,?_⟩
  -- Mathlib's cycle removal only deletes vertices, preserving disjointness.
  intro i j ne z hi hj
  exact ne (unique inj (mem i z ((p i).support_bypass_subset_support hi))
    (mem j z ((p j).support_bypass_subset_support hj)))
end GNRS.Grid
