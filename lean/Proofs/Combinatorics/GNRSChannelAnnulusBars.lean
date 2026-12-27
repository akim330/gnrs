import Proofs.Combinatorics.GNRSChannelAnnulusJoin
import Proofs.Combinatorics.GNRSChannelAnnulusAssign

/-!
# Preserving specified bar paths in the marked belt

Using the original bar lists, rather than selecting arbitrary paths
inside connected reserves, preserves any prescribed radial portions
at the two ends. Beyond the selected range the list can be empty.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Disc Set Strip

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {n d w k a p : ℕ}
  {u v : Fin w → V} {P : Fin w → List V}

/-- Disjoint simple paths in the society whose only old rim
vertices are their two specified endpoints. -/
structure Bars (G : SimpleGraph V) (S R : Set V) (u v : Fin w → V)
    (P : Fin w → List V) : Prop where
  line : ∀ i, Line G (u i) (v i) (P i)
  sub : ∀ i, nodes (P i) ⊆ S
  trim : ∀ i, ∀ z ∈ P i, z ∈ R → z = u i ∨ z = v i
  apart : ∀ i j, i ≠ j → Disjoint (nodes (P i)) (nodes (P j))

def total (P : Fin w → List V) (i : ℕ) := if h : i < w then P ⟨i,h⟩ else []

theorem total_at (P : Fin w → List V) (i : Fin w) : total P i.val = P i := by
  rw [total,dite_eq_left i.isLt]

theorem Bars.join (bars : Bars G S R u v P) {A B : Wing G S w k}
    (dis : Disjoint A.footprint B.footprint) (rim : R = nodes A.rim ∪ nodes B.rim)
    (top : ∀ i : Fin w, A.pin i.val = u i) (bot : ∀ i : Fin w, B.pin i.val = v i) :
    Wing.Join A B R (total P) := by
  have line (i : Fin w) : Line G (A.pin i.val) (B.pin i.val) (total P i.val) := by
    rw [total_at,top,bot]
    exact bars.line i
  have trim (i : Fin w) (z) (m : z ∈ total P i.val) (r : z ∈ R) :
      z = A.pin i.val ∨ z = B.pin i.val := by
    rw [total_at] at m
    rw [top,bot]
    exact bars.trim i z m r
  refine ⟨dis,rim,fun i hi => line ⟨i,hi⟩,?_,fun i hi => trim ⟨i,hi⟩,?_⟩
  · intro i hi
    rw [total,dite_eq_left hi]
    exact bars.sub _
  intro i j hi hj ne
  rw [total,total,dite_eq_left hi,dite_eq_left hj]
  exact bars.apart _ _ (fun e => ne (congrArg Fin.val e))

/-- Transport the two wings to an actual belt. All lists, including
the bars, are retained literally. -/
theorem Bars.belt (bars : Bars G S R u v P) {A B : Wing G S w k}
    (dis : Disjoint A.footprint B.footprint) (rim : R = nodes A.rim ∪ nodes B.rim)
    (top : ∀ i : Fin w, A.pin i.val = u i) (bot : ∀ i : Fin w, B.pin i.val = v i)
    (room : 6*p+3 ≤ k) :
    ∃ (M : Belt G S p w (2*k+1) k) (m : Marks M R),
      m.block true = A.block ∧ m.block false = B.block ∧
      m.pin true = A.pin ∧ m.pin false = B.pin ∧ ∀ i : Fin w, m.bar i.val = P i := by
  have h := bars.join dis rim top bot
  exact ⟨h.belt room,h.marks room,rfl,rfl,rfl,rfl,total_at P⟩

#print axioms Bars.join
#print axioms Bars.belt

end GNRS.Flat.Channel
