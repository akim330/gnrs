import Proofs.Combinatorics.GNRSFanBasic
import Mathlib.Data.Set.Card

/-!
# The direct fan case of Step 15

In Kawarabayashi, Thomas and Wollan, arXiv:2010.12397,
`secMainLemma_exact.tex`, paths to the rim may share the apex and
nothing else. Deleting their first edges gives a vertex-disjoint
linkage in the graph with the apex removed. The retained paths may
be single vertices when a neighbor is already on the rim.
-/

namespace GNRS.Fan
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {z : V} {Y : Set V} {m : ℕ}

/-- Each spoke is nontrivial because the rim misses the apex.
Its tail avoids the apex because the spoke is simple. -/
lemma inside_of_direct (hz : z ∉ Y) (fan : Direct G z Y m) :
    Inside G {z}ᶜ (G.neighborSet z) Y m := by
  obtain ⟨b,p,ends,apart⟩ := fan
  have pos (i : Fin m) : ¬ (p i).Nil :=
    Walk.not_nil_of_ne (fun e => hz (e.symm ▸ (ends i).1))
  have split (i : Fin m) : z :: (p i).tail.support = (p i).support :=
    Walk.cons_support_tail (pos i)
  have avoids (i : Fin m) : ∀ v ∈ (p i).tail.support, v ∈ ({z} : Set V)ᶜ := by
    have nd := (ends i).2.support_nodup
    rw [← split i,List.nodup_cons] at nd
    intro v hv eq
    exact nd.1 ((show v = z from eq) ▸ hv)
  let a' (i : Fin m) : ↥(({z} : Set V)ᶜ) :=
    ⟨(p i).snd,avoids i _ (p i).tail.start_mem_support⟩
  let b' (i : Fin m) : ↥(({z} : Set V)ᶜ) :=
    ⟨b i,avoids i _ (p i).tail.end_mem_support⟩
  let q (i : Fin m) := (p i).tail.induce {z}ᶜ (avoids i)
  have back (i : Fin m) (x : ↥(({z} : Set V)ᶜ)) (hx : x ∈ (q i).support) :
      x.val ∈ (p i).support := by
    rw [← split i]
    apply List.mem_cons_of_mem
    simpa only [q,Walk.support_induce,List.mem_attachWith] using hx
  refine ⟨a',b',q,?_,?_⟩
  · intro i
    exact ⟨(p i).adj_snd (pos i),(ends i).1,Walk.isPath_induce.mpr (ends i).2.tail⟩
  · intro i j ne x hi hj
    exact x.property (apart i j ne _ (back i x hi) (back j x hj))

/-- Add the edge from the apex to each initial vertex. The linkage
is entirely in the complement of the apex, so the first step never
creates a repetition. -/
lemma direct_of_inside (link : Inside G {z}ᶜ (G.neighborSet z) Y m) :
    Direct G z Y m := by
  obtain ⟨a,b,p,ends,apart⟩ := link
  let e : G.induce {z}ᶜ →g G := (Embedding.induce _).toHom
  have first (i : Fin m) : G.Adj z (e (a i)) := (ends i).1
  let q (i : Fin m) := ((p i).map e).cons (first i)
  refine ⟨fun i => e (b i),q,?_,?_⟩
  · intro i
    refine ⟨(ends i).2.1,(Walk.cons_isPath_iff ..).mpr
      ⟨(ends i).2.2.map Subtype.val_injective,?_⟩⟩
    intro hz
    rw [Walk.support_map] at hz
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hz
    exact x.property hx
  · intro i j ne x hi hj
    simp only [q,Walk.support_cons,List.mem_cons,Walk.support_map,List.mem_map] at hi hj
    rcases hi with eq | ⟨u,hu,eu⟩
    · exact eq
    rcases hj with eq | ⟨v,hv,ev⟩
    · exact eq
    have eq : u = v := Subtype.ext (eu.trans ev.symm)
    exact (apart i j ne _ hu (eq.symm ▸ hv)).elim

/-- Equivalence of the shared-apex and apex-deleted conventions. -/
theorem direct_iff (hz : z ∉ Y) :
    Direct G z Y m ↔ Inside G {z}ᶜ (G.neighborSet z) Y m :=
  ⟨inside_of_direct hz,direct_of_inside⟩

/-- Keep the first m members of a linkage of order m+1. Their
initial vertices give m distinct neighbors even for m = 0. -/
theorem direct_exit (link : Inside G {z}ᶜ (G.neighborSet z) Y (m+1)) :
    ∃ W : Set V, W ⊆ {z}ᶜ ∧ W.ncard = m ∧ (∀ w ∈ W, G.Adj z w) ∧
      Inside G {z}ᶜ W Y m := by
  obtain ⟨a,b,p,ends,apart⟩ := link
  let w (i : Fin m) := (a i.castSucc).val
  have inj : Function.Injective w := by
    intro i j eq
    by_contra ne
    have he : a i.castSucc = a j.castSucc := Subtype.ext eq
    exact apart i.castSucc j.castSucc ((Fin.castSucc_injective _).ne ne)
      _ (p i.castSucc).start_mem_support (he.symm ▸ (p j.castSucc).start_mem_support)
  refine ⟨range w,range_subset_iff.mpr (fun i => (a i.castSucc).property),
    (ncard_range_of_injective inj).trans (Nat.card_fin m),?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (ends i.castSucc).1
  · refine ⟨fun i => a i.castSucc,fun i => b i.castSucc,fun i => p i.castSucc,?_,?_⟩
    · intro i
      exact ⟨⟨i,rfl⟩,(ends i.castSucc).2⟩
    · exact fun i j ne => apart _ _ ((Fin.castSucc_injective _).ne ne)

#print axioms inside_of_direct
#print axioms direct_of_inside
#print axioms direct_iff
#print axioms direct_exit

end GNRS.Fan
