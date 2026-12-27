import Proofs.Combinatorics.GNRSStripPair

/-!
# Connected domains of simultaneous windows

The central row contains a connected run of cells in the first
buffer. The retained area consists exactly of components attached
to these cells. This makes an area a private source of paths from
any neighboring deleted vertex to either bank of the transaction.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R J Z : Set V}
    {p w h k n d a c q n' d' a' c' : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {T : Channel G n' d'} {z : Survey T S J a' c'}
    {M : Belt G S p w h k} {m : Marks M R} {rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q} {A B : List V} {W : Blocks w q}
    {b : Fin n'} {g : Fin w → Fin n'}


namespace Belt
variable {x y : V}

/-- A vertex has a direct attachment to the retained area. -/
def sees (M : Belt G S p w h k) (W : Blocks w q) (Z : Set V) (i : Fin q) (x : V) :=
  x ∈ S ∧ ∃ y ∈ M.area W i Z, G.Adj x y

lemma inside_area : M.area W i Z ⊆ S \ Z := domain_sub _ _ _ _ _

lemma mark_area (m : x ∈ M.area W i Z) (mark : x ∈ M.marks) :
    x ∈ (M.layers W).zone 1 i := domain_mark m mark

namespace Quiet
variable (u : M.Quiet W Z i)
include u

lemma line {j : ℕ} (m : x ∈ M.cell (W.left i-1) k)
    (lo : W.left i-1 ≤ j) (hi : j ≤ W.right i+1) (b : y ∈ M.cell j k) :
    Via G (M.area W i Z) x y := by
  have kh : k < h := by have := M.below; omega
  have bound := W.stop i
  induction j,lo using Nat.le_induction generalizing y with
  | base => exact Via.along (M.conn (by omega) kh) (M.dom_cell W u le_rfl hi) m b
  | succ j hj ih =>
    obtain ⟨v,l,z,r,e⟩ := M.hor (x := j) (by omega) kh
    have step := M.dom_cell W u (by omega) hi
    exact ((ih (by omega) l).step (step r) e).trans (Via.along (M.conn (by omega) kh) step r b)

theorem connected : (G.induce (M.area W i Z)).Connected := by
  have hi : W.left i-1 ≤ W.right i+1 := by have := W.ordered i; omega
  obtain ⟨x,m⟩ := Disc.inhabited (M.conn (x := W.left i-1) (y := k)
    (by have := W.stop i; omega) (by have := M.below; omega))
  apply Via.gather (M.dom_cell W u le_rfl hi m)
  intro y h
  obtain ⟨v,mark,r⟩ := bank_access G _ _ y h
  have d : v ∈ M.area W i Z := r.finish
  obtain ⟨j,lo,high,b⟩ := M.dom_mark W d
    ((M.layers W).marked i ((M.layers W).mono (by decide : 1 ≤ 2) le_rfl i mark))
  exact (u.line m lo high b).trans r.symm

lemma pin (m : Marks M R) (e : Bool) :
    m.pin e (W.left i) ∈ M.area W i Z :=
  M.dom_cell W u (by omega) (by have := W.ordered i; omega)
    (m.pin_mem e (by have := W.stop i; have := W.ordered i; omega))

lemma reaches (m : Marks M R) (e : Bool) (h : M.sees W Z i x) :
    Via G (insert x (M.area W i Z)) x (m.pin e (W.left i)) := by
  obtain ⟨y,b,adj⟩ := h.2
  exact Via.along (insert_connected u.connected b adj) Subset.rfl (.inl rfl) (.inr (u.pin m e))

#print axioms line
#print axioms connected
#print axioms pin
#print axioms reaches
end Quiet
#print axioms sees
#print axioms inside_area
#print axioms mark_area
end Belt
end GNRS.Strip
