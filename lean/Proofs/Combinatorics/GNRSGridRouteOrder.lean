import Proofs.Combinatorics.GNRSGridRouteCut
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Sort

/-!
# Ordering columns at a critical edge

Use the very first visit of the distinguished row to a new column.
The incoming edge cannot lie within any column, so deleting it gives
a small separator. A column avoiding the separator is entirely on one
side. Consequently all its contacts with each row have the same
position relative to that row's cut as the first visit has relative
to the distinguished cut.
-/

noncomputable section
open scoped Classical Sym2
namespace GNRS.Grid.Route
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {t h : ℕ} {x y : V}

/-- The columns need only be connected. Internal repetitions along
a horizontal row are allowed. -/
structure Columns (G : SimpleGraph V) (h : ℕ) where
  q : Fin h → Set V
  conn : ∀ j, (G.induce (q j)).Connected
  apart : ∀ i j, i ≠ j → Disjoint (q i) (q j)

namespace Columns
variable (Q : Columns G h)

/-- Sort the specified columns by their first appearance on a walk.
Every positive first appearance is preceded by a noncolumn edge. -/
theorem first_contacts (p : G.Walk x y) (J : Finset (Fin h))
    (hit : ∀ j ∈ J, ∃ z ∈ p.support, z ∈ Q.q j) :
    ∃ (f : Fin J.card → Fin h) (g : Fin J.card ↪o ℕ),
      Function.Injective f ∧ (∀ i, f i ∈ J) ∧
      (∀ i, g i ≤ p.length ∧ p.getVert (g i) ∈ Q.q (f i)) ∧
      ∀ i, 0 < g i → ∀ j, p.getVert (g i - 1) ∈ Q.q j → p.getVert (g i) ∉ Q.q j := by
  let times (j : Fin h) := {k : ℕ | p.getVert k ∈ Q.q j}
  let first (j : Fin h) := sInf (times j)
  have contact (j) (hj : j ∈ J) : first j ≤ p.length ∧ p.getVert (first j) ∈ Q.q j := by
    obtain ⟨z,hz,hq⟩ := hit j hj
    obtain ⟨a,rfl,ha⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    exact ⟨(Nat.sInf_le (s := times j) (m := a) hq).trans ha,Nat.sInf_mem (s := times j) ⟨a,hq⟩⟩
  have inj : Set.InjOn first ↑J := by
    intro i hi j hj eq
    by_contra ne
    have a := (contact i hi).2
    rw [eq] at a
    exact Set.disjoint_left.mp (Q.apart _ _ ne) a (contact j hj).2
  let g := (J.image first).orderEmbOfFin (Finset.card_image_of_injOn inj)
  choose f mem eq using fun i => Finset.mem_image.mp
    ((J.image first).orderEmbOfFin_mem (Finset.card_image_of_injOn inj) i)
  have e (i) : first (f i) = g i := eq i
  have at_pos (i) : g i ≤ p.length ∧ p.getVert (g i) ∈ Q.q (f i) := by
    rw [← e]
    exact contact _ (mem _)
  refine ⟨f,g,fun i k h => g.injective ((e i).symm.trans
    ((congrArg first h).trans (e k))),mem,at_pos,?_⟩
  intro i pos j before after
  have same : j = f i := Classical.byContradiction fun ne =>
    Set.disjoint_left.mp (Q.apart _ _ ne) after (at_pos i).2
  subst j
  have le : first (f i) ≤ g i - 1 := Nat.sInf_le before
  rw [e] at le
  omega

/-- An undeleted connected column avoiding the separator cannot
move between open sides. Propagate membership along its own walk. -/
private theorem constant_side {A B : Set V}
    (sep : Separation (G.deleteEdges {s(x,y)}) A B)
    (free : ∀ j, x ∈ Q.q j → y ∉ Q.q j)
    {j : Fin h} (off : Disjoint (Q.q j) (A ∩ B)) (a b : Q.q j) :
    a.val ∈ A ↔ b.val ∈ A := by
  have sub {v w : Q.q j} (e : (G.induce (Q.q j)).Adj v w) :
      (G.deleteEdges {s(x,y)}).Adj v.val w.val := by
    refine deleteEdges_adj.mpr ⟨e,?_⟩
    intro h
    rcases Sym2.eq_iff.mp (show s(v.val,w.val) = s(x,y) from h) with ⟨vx,wy⟩ | ⟨vy,wx⟩
    · exact free j (vx ▸ v.property) (wy ▸ w.property)
    · exact free j (wx ▸ w.property) (vy ▸ v.property)
  have push {v w : Q.q j} (e : (G.induce (Q.q j)).Adj v w) (hv : v.val ∈ A) :
      w.val ∈ A := by
    by_contra hw
    have cov : w.val ∈ A ∪ B := by rw [sep.cover]; trivial
    exact sep.apart _ ⟨hv,fun h => Set.disjoint_left.mp off v.property ⟨hv,h⟩⟩
      _ ⟨cov.resolve_left hw,hw⟩ (sub e)
  obtain ⟨p⟩ := Q.conn j a b
  induction p with
  | nil => rfl
  | cons e _ ih => exact (Iff.intro (push e) (push e.symm)).trans ih

/-- A cut on each row together with a small exceptional set for
the whole column family. The equivalence compares an arbitrary hit
on the distinguished row with an arbitrary hit on another row. -/
theorem profile [Fintype V] (R : Rows G t) {S T : Set V}
    (src : ∀ i, R.a i ∈ S) (dst : ∀ i, R.b i ∈ T)
    (critical : Critical G S T Q.q t)
    (u : Fin t) (m : ℕ) (hm : m < (R.p u).length)
    (free : ∀ j, (R.p u).getVert m ∈ Q.q j → (R.p u).getVert (m+1) ∉ Q.q j) :
    ∃ (W : Set V) (cut : Fin t → ℕ), W.ncard < t ∧
      ∀ j, Disjoint (Q.q j) W →
      ∀ a, a ≤ (R.p u).length → (R.p u).getVert a ∈ Q.q j →
      ∀ i b, b ≤ (R.p i).length → (R.p i).getVert b ∈ Q.q j →
        (b < cut i ↔ a < m+1) := by
  obtain ⟨A,B,sep,hA,hB,small⟩ := critical _ _ ((R.p u).adj_getVert_succ hm) free
  obtain ⟨cut,eq,which⟩ := R.split hm sep (fun i => hA (src i)) (fun i => hB (dst i)) small
  refine ⟨A ∩ B,cut,small,?_⟩
  intro j off a ha qa i b hb qb
  rw [← eq,which i b hb (Set.disjoint_left.mp off qb),which u a ha (Set.disjoint_left.mp off qa)]
  exact Q.constant_side sep free off ⟨_,qb⟩ ⟨_,qa⟩

#print axioms Columns
#print axioms first_contacts
#print axioms constant_side
#print axioms profile

end Columns
end GNRS.Grid.Route
