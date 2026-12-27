import Proofs.Combinatorics.GNRSDepthBankEdges

/-!
# The two seams of a strip

Two vertex-disjoint paths, each having at least one side, give
Euler increment one. This formula works for any placement of
the two paths in the old boundary, including different holes.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc List
variable {L M N A B C D U O : List V} {x y a b c r : V}

variable {P Q X Y : List V} {R R' H F : Set (List V)} {S T : Set V}
  {G : SimpleGraph V} {d : ℕ}

namespace Strip
variable {E J K : V → V → Prop}

/-- The two sewing paths with distinct endpoints. -/
structure Banks (A C : List V) : Prop where
  nd : (A ++ C).Nodup
  first : 2 ≤ A.length
  second : 2 ≤ C.length

namespace Banks

theorem mk_four (nd : (four a U b M c O r N).Nodup) :
    Banks (segment a U b) (segment c O r) := by
  have e : ((segment a U b ++ M) ++ (segment c O r ++ N)).Nodup := by
    simpa [segment,four] using nd
  exact ⟨e.sublist ((List.sublist_append_left ..).append (List.sublist_append_left ..)),
    segment_length,segment_length⟩

variable (h : Banks A C)
include h

theorem apart : Disjoint (nodes A) (nodes C) :=
  Set.disjoint_left.mpr fun _ a c => (List.nodup_append'.mp h.nd).2.2 a c

theorem contact (hx : x ∈ nodes A ∪ nodes C) : ∃ y, pair A C x y := by
  rcases hx with a|c
  · obtain ⟨y,e⟩ := Along.incident h.first a
    exact ⟨y,.inl e⟩
  obtain ⟨y,e⟩ := Along.incident h.second c
  exact ⟨y,.inr e⟩

theorem count [Finite V] :
    {p : V × V | pair A C p.1 p.2}.ncard + 2*2 = 2*(nodes A ∪ nodes C).ncard := by
  have sep : Disjoint (alongDarts A) (alongDarts C) :=
    Set.disjoint_left.mpr (fun _ a c => Set.disjoint_left.mp h.apart (Along.left a) (Along.left c))
  have af := (List.nodup_append'.mp h.nd).1
  have cf := (List.nodup_append'.mp h.nd).2.1
  have a := Along.count af (List.length_pos_iff.mp (by have := h.first; omega))
  have c := Along.count cf (List.length_pos_iff.mp (by have := h.second; omega))
  change (alongDarts A ∪ alongDarts C).ncard + 2*2 = _
  rw [Set.ncard_union_eq sep,Set.ncard_union_eq h.apart]
  omega

end Banks

namespace Exchange
variable (h : Exchange R R' L (pair A C) J K) (paths : Banks A C)
    (meet : S ∩ T = nodes A ∪ nodes C) (other : ∀ x y, Rim H x y → x ∉ T)
include h paths meet other

theorem sew [Finite V] (inside : nodes L ⊆ T) :
    Sewing S T (R ∪ H) (R' ∪ H) L 2 := by
  refine ⟨?_,?_,h.update other inside,?_⟩
  · rw [meet]
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil A (List.length_pos_iff.mp (by
      have := paths.first
      omega))
    exact ⟨x,.inl m⟩
  · intro x a b
    obtain ⟨y,e⟩ := paths.contact (meet.subset (show x ∈ S ∩ T from ⟨a,b⟩))
    exact ⟨y,(h.full other inside).mpr e⟩
  have eq : {p : V × V | Rim (R ∪ H) p.1 p.2 ∧ Border L p.1 p.2} =
      {p : V × V | pair A C p.1 p.2} := by ext; exact h.full other inside
  rw [eq,meet]
  exact paths.count

theorem attach [Finite V] (B : Surface S (R ∪ H) d) (D : Disc.Patch G T L F) :
    ∃ C : Surface (S ∪ T) (R' ∪ H) (d+1),
      ∀ x y, C.Edge x y ↔ B.Edge x y ∨ Side (polygons F) x y :=
  B.sew D (h.sew paths meet other D.inside) rfl

#print axioms Banks
#print axioms Banks.mk_four
#print axioms Banks.apart
#print axioms Banks.contact
#print axioms Banks.count
#print axioms sew
#print axioms attach

end Exchange
end Strip
end GNRS.Depth
