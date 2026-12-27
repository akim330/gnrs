import Proofs.Combinatorics.GNRSStripCorners
import Proofs.Combinatorics.GNRSEarSplit
import Proofs.Combinatorics.GNRSDiscEmbedding

/-!
# Ordered bars crossing a robust rectangular disk

Use open interval indices throughout. New cuts at i and j will
retain the original indices and the original reserves at all
unselected positions. The top pins occur in increasing order,
the bottom pins in decreasing order on the listed boundary.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set
open GNRS.Strip (Corners)

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y P Q U₀ U₁ U₂ O₀ O₁ O₂ : List V} {a b c x y z w : V}
  {S T A B C D K F : Set V} {d : Corners V}
  {l r i j t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

/-- A rectangle carrying the interior bars between l and r. -/
structure Ladder (G : SimpleGraph V) (S : Set V) (d : Corners V)
    (l r : ℕ) (pin : Bool → ℕ → V) (bar : ℕ → Set V) : Prop where
  frame : Disc.Frame G S d.rim
  thread : ∀ t, l < t → t < r →
    Ear.Thread G S (nodes d.rim) (pin true t) (pin false t) (bar t)
  apart : ∀ i j, l < i → i < j → j < r → Disjoint (bar i) (bar j)
  high : ∀ t, l < t → t < r → pin true t ∈ d.U
  low : ∀ t, l < t → t < r → pin false t ∈ d.O
  asc : ∀ i j, l < i → i < j → j < r → [pin true i,pin true j] <+ d.U
  desc : ∀ i j, l < i → i < j → j < r → [pin false j,pin false i] <+ d.O

namespace Ladder
variable (R : Ladder G S d l r pin bar)
include R

theorem patch [Finite V] : ∃ F, Disc.Patch G S d.rim F :=
  R.frame.patch (by simp [Corners.rim,Depth.Strip.four]; omega)

theorem distinct (li : l < i) (ir : i < r) (lj : l < j) (jr : j < r) (ne : i ≠ j) :
    Disjoint (bar i) (bar j) := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact R.apart _ _ li h jr
  exact (R.apart _ _ lj h ir).symm

/-- Any desired reserve can instead be read as a simple path.
All incidences away from its endpoints avoid the rim. -/
theorem line (lt : l < t) (tr : t < r) :
    ∃ P, Line G (pin true t) (pin false t) (Depth.segment (pin true t) P (pin false t)) ∧
      nodes (Depth.segment (pin true t) P (pin false t)) ⊆ bar t ∧
      Disjoint (nodes P) (nodes d.rim) := by
  have h := R.thread t lt tr
  obtain ⟨W,q,sub⟩ := (Via.along h.conn Set.Subset.rfl h.left h.right).line
  obtain ⟨P,rfl⟩ := path_form q.first q.last h.ne
  refine ⟨P,q,sub,?_⟩
  apply Set.disjoint_left.mpr
  intro x hx m
  have first := (List.nodup_cons.mp q.nd).1
  have second := (List.nodup_cons.mp q.nd).2.disjoint
  rcases h.ends x (sub (List.mem_cons_of_mem _ (mem_append_left _ hx))) m with eq|eq
  · exact first (eq ▸ mem_append_left _ hx)
  exact second hx (List.mem_singleton.mpr eq)

#print axioms Ladder
#print axioms patch
#print axioms distinct
#print axioms line

end Ladder
end GNRS.Tiles
