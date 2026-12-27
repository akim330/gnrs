import Proofs.Combinatorics.GNRSCylinderShield

/-!
# Nested circuits in a protected collar

For every nonterminal row the sign toward the old perimeter can
be fixed using the first row. All intervening radial interiors
have the sign of the nearer endpoint on the requested side.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

/-- The rows with smaller indices are all on the old perimeter
side, with the later ones strictly in the new disk. -/
structure Oriented (U : Channel P n d) (r : ℕ)
    (h : Halo G Z K R D₀ (U.wheel r).rim) : Prop where
  before : ∀ s < r, Drum.AtSide h.index (nodes (U.wheel s).rim) h.sign
  after : ∀ s, r < s → s ≤ d → Drum.AtSide h.index (nodes (U.wheel s).rim) (-h.sign)

/-- Leave the old first row unused. Every other circuit and every
radial interior beyond it is strictly before the frontier. -/
structure Nest (G : SimpleGraph V) (Z K R : Set V) (D₀ : Column.Rotation P)
    (U : Channel P n d) : Prop where
  near : ∀ r, 0 < r → r ≤ d → nodes (U.wheel r).rim ⊆ K \ R
  mid : ∀ r, 0 < r → r < d → ∀ j, nodes (U.mid r j) ⊆ K \ R
  orient : ∀ r, 0 < r → r < d →
    ∃ h : Halo G Z K R D₀ (U.wheel r).rim, Oriented U r h

namespace Drum
variable {M : Drum P K f n a} {U : Channel P n d} {W : Wheel P n}

omit [Fintype V] in
lemma safe (hr : 0 < r) (hd : r < a) : M.level r ⊆ K \ Set.range f := by
  rintro x ⟨j,m⟩
  exact ⟨M.inside r hd j m,Set.disjoint_left.mp (M.deep r hd hr j) m⟩

theorem Follows.nest (c : M.Follows d U) (b : Casing G P Z K (Set.range f))
    (D₀ : Column.Rotation P) : Nest G Z K (Set.range f) D₀ U := by
  have room := c.room
  have near (r) (pos : 0 < r) (rd : r ≤ d) :=
    (c.trace _ rd).on_level.trans (safe pos (by omega))
  refine ⟨near,?_,?_⟩
  · intro r pos rd j x hx
    obtain ⟨u,l,s,b⟩ := (c.link r rd j).localize hx
    exact safe (by omega : 0 < u) (by omega) (M.on_level _ _ b)
  intro r hr hd
  let I := (U.wheel r).circuit.labeling D₀
  obtain ⟨σ,sign,left,right⟩ := (c.trace r hd.le).nested I hr (by omega)
  have dis : Disjoint (Set.range f) (nodes (U.wheel r).rim) :=
    Set.disjoint_right.mpr fun _ m => (near _ hr hd.le m).2
  obtain ⟨g,_,contact⟩ := M.order
  let j : Fin n := ⟨0,by have := (U.wheel r).count; omega⟩
  have shore := (left 0 hr).same b.outer dis
    ⟨f (g j),Set.mem_range_self _,M.on_level _ _ (contact j)⟩
  exact ⟨⟨b,(U.wheel r).circuit,I,σ,sign,shore⟩,
    fun s h => (left _ h).smaller (c.trace _ (by omega)).on_level,
    fun s h y => (right _ h (by omega)).smaller (c.trace _ y).on_level⟩

end Drum

namespace Oriented

variable {U : Channel P n d} {h : Halo G Z K R D₀ (U.wheel r).rim}
  (o : Oriented U r h)
include o

lemma inward (rd : r ≤ d) (sr : s < r) (j : Fin n) :
    Drum.AtSide h.index (nodes (U.mid s j)) h.sign := by
  have sd : s < d := sr.trans_le rd
  exact Drum.AtSide.stem (U.path _ sd j) (o.before s sr)
    ((U.wheel s).sub _ (U.first _ sd j)) (U.clear _ sd j _ rd)

lemma outward (rs : r ≤ s) (sd : s < d) (j : Fin n) :
    Drum.AtSide h.index (nodes (U.mid s j)) (-h.sign) := by
  have a := (U.path _ sd j).reverse
  rw [Depth.Strip.reverse] at a
  rw [← nodes_reverse]
  exact Drum.AtSide.stem a (o.after (s+1) (by omega) sd)
    ((U.wheel _).sub _ (U.last _ sd j)) (by rw [nodes_reverse]; exact U.clear _ sd j _ (by omega))

lemma behind (u : Nest G Z K R D₀ U) (hr : 0 < r) (rs : r ≤ s) (sd : s ≤ d) :
    nodes (U.wheel s).rim ⊆ h.core := by
  rcases eq_or_lt_of_le rs with rfl | lt
  · exact fun _ m => h.rim m
  exact fun x m => ⟨(u.near _ (hr.trans lt) sd m).1,.inr (o.after s lt sd x m).2⟩

lemma mid_core (u : Nest G Z K R D₀ U) (hr : 0 < r) (rs : r ≤ s) (sd : s < d)
    (j : Fin n) : nodes (U.mid s j) ⊆ h.core :=
  fun x m => ⟨(u.mid _ (hr.trans_le rs) sd j m).1,.inr (o.outward rs sd j x m).2⟩

#print axioms inward
#print axioms outward
#print axioms behind
#print axioms mid_core

end Oriented
#print axioms Oriented
#print axioms Nest
#print axioms Drum.safe
#print axioms Drum.Follows.nest
end GNRS.Flat
