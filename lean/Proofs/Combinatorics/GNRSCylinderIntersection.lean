import Proofs.Combinatorics.GNRSCylinderCrossing
import Proofs.Combinatorics.GNRSTilesActive

/-!
# The annulus is an actual part of the deeper exterior

The part of a disk between two selected wheels can be used
without any virtual edges. Its adjacency is exactly the
intersection of the first disk including its circuit with the
second exterior including its circuit.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}


namespace Halo
variable (l : Halo G Z K R D₀ L) (conn : Tiles.Biconnected P K)
  {M : List V} (h : Halo G Z K R D₀ M)

lemma strict_off (e : h.closed.Adj x y) (b : Border M x y) : False := by
  have := h.index.border h.cycle b
  have := e.2
  have := h.nz
  omega

lemma not_closed (e : h.rest.Adj x y) : ¬h.closed.Adj x y :=
  fun u => e.1.2 ⟨u,h.assigned u,h.assigned u.symm⟩

lemma annulus_edge (sep : Disjoint (nodes L) (nodes M)) :
    ((l.sheet conn).strip (h.sheet conn)).Adj x y ↔
      (l.sheet conn).graph.Adj x y ∧ h.rest.Adj x y := by
  rw [(l.sheet conn).strip_iff (h.sheet conn) sep,l.sheet_core,h.sheet_core,
    l.supported,h.supported,h.sheet_adj]
  constructor
  · rintro ⟨e,b⟩
    have no : ¬h.closed.Adj x y :=
      fun u => b.elim (fun f => f (.inl u)) (fun r => h.strict_off u r)
    have clean (x y : V) (m : (l.sheet conn).graph.Adj x y) : x ∉ Z :=
      Set.disjoint_left.mp l.flat.clean (l.flat.ends m.1)
    exact ⟨e,⟨l.sheet_edge conn e,fun f => no f.1⟩,clean _ _ e,clean _ _ e.symm⟩
  rintro ⟨e,f⟩
  exact ⟨e,or_iff_not_imp_left.mpr (fun u => (not_not.mp u).resolve_left (h.not_closed f))⟩

lemma zone_eq :
    (l.sheet conn).zone (h.sheet conn) = l.core ∩ h.society := by
  ext x
  have eq := h.society_iff (x := x)
  change x ∈ l.core ∧ ¬(x ∈ h.core ∧ x ∉ M) ↔ x ∈ l.core ∧ x ∈ h.society
  rw [eq]
  tauto

lemma annulus_actual (sep : Disjoint (nodes L) (nodes M)) :
    (l.sheet conn).strip (h.sheet conn) ≤ Steiner.internal h.rest h.society := by
  intro x y e
  have b := ((l.annulus_edge conn h sep).mp e).2
  exact ⟨b,h.before b,h.before b.symm⟩

#print axioms strict_off
#print axioms not_closed
#print axioms annulus_edge
#print axioms zone_eq
#print axioms annulus_actual

end Halo
end GNRS.Flat
