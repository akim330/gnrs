import Proofs.Combinatorics.GNRSDiscCuts
import Proofs.Combinatorics.GNRSFlatTarget
import Mathlib.Data.List.FinRange

/-!
# From the flat disk interface to the recursive disk certificate

Pass from the prescribed finite order to its list without changing
the no-cross hypothesis. This conversion works for every finite order,
including fewer than four ports.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc List

variable {V : Type*} {G : SimpleGraph V} {D : Set V} {p : ℕ} {f : Fin p → V}

lemma NoCross.clear (h : NoCross G D f) : Clear G D (List.ofFn f) := by
  rintro a b c d order ⟨A,B,s,t,ca,cb,sep,aa,ac,bb,bd⟩
  rw [List.ofFn_eq_map] at order
  obtain ⟨J,j,eq⟩ := List.sublist_map_iff.mp order
  have k := (List.pairwise_lt_finRange _).sublist j
  match J with
  | [i,j,k',l] =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl,_⟩ := eq
    simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff,
      or_false, forall_eq_or_imp, forall_eq] at k
    exact h i j k' l k.1.1 k.2.1.1 k.2.2.1 A B s t ca cb sep aa ac bb bd
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at eq

lemma NoCross.cuts [Finite V] (h : NoCross G D f) (inj : Function.Injective f)
    (inside : ∀ i, f i ∈ D) :
    ∃ K, Set.range f ⊆ K ∧ K ⊆ D ∧ Small G D K ∧
      Cuts (torso G (D \ K)) K (List.ofFn f) := by
  have e : nodes (List.ofFn f) = Set.range f := by ext; simp [Set.mem_range]
  obtain ⟨K,s,t,small,c⟩ := h.clear.cuts (List.nodup_ofFn.mpr inj)
    (by rw [e]; rintro _ ⟨i,rfl⟩; exact inside i)
  rw [e] at s
  exact ⟨K,s,t,small,c⟩

#print axioms NoCross.clear
#print axioms NoCross.cuts
end GNRS.Flat
