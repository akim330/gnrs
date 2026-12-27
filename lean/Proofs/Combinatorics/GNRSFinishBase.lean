import Proofs.Combinatorics.GNRSSurgeryState
import Proofs.Combinatorics.GNRSFinishCross

/-!
# The bounds that hold in every active cell

The routes of a pattern at row r stay on the society side of that row.
A circuit 2(p+1)+1 rows farther out has an annulus behind these
routes, so the clique exclusions apply to them. Here p = t+t, and t is
the order of the excluded biclique. The empty family realizes a
pattern with no parts, and a cell without a cross has no crooked
transaction at its outermost usable circuit.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V}
  {T Z : Set V} {n d t r b s : ℕ}

namespace Active
variable {a : Active E T Z M n d}

/-- Larger patterns imply smaller ones, so freeness is antitone. -/
theorem Free.mono {P Q : Family n → Prop} (h : a.Free s Q)
    (sub : ∀ F, P F → Q F) : a.Free s P := by
  rintro r lo hi ⟨D,c,l,o,F,B,m,p,e⟩
  exact h r lo hi ⟨D,c,l,o,F,B,m,sub F p,e⟩

/-- The routes at row r belong to the residual graph of every circuit
farther out. -/
theorem outer_routes {D : Column.Rotation a.P} (c : a.Cuts D) (ok : Narrow G E T Z)
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim} (v : Oriented a.U r l)
    {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}
    {F : Family n} {B : Chord n → Set V} (lo : 1 ≤ r) (rb : r < b) (bd : b ≤ d)
    (o : Oriented a.U b h) (e : Ear.Routes (internal E T) (a.region l) (a.U.stop (r-1)) F B) :
    Ear.Routes h.rest (a.region l) (a.U.stop (r-1)) F B := by
  have away : a.region l ⊆ h.coreᶜ := o.early c.nest v lo rb bd
  refine ⟨fun p m => ?_,e.disjoint⟩
  have q := e.route p m
  refine ⟨q.sub,q.conn.mono ?_,q.ends⟩
  intro x y adj
  have f : (internal E T).Adj x.val y.val := adj
  have g := ok _ f.2.1 _ f.2.2 f.1
  exact h.outside_edge (away (q.sub x.property)) f g.2.1 g.2.2

/-- A pattern at a row with enough spare rows lies in front of a
circuit whose annulus excludes large cliques. -/
theorem Routed.outer {Q : Family n → Prop} (w : a.Routed r Q) (ok : Narrow G E T Z)
    (lo : 1 ≤ r) (hi : r + (2*(t+t+1)+2) ≤ d) :
    ∃ (D : Column.Rotation a.P) (_ : a.Cuts D) (b : ℕ)
      (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim) (_ : Oriented a.U r l)
      (h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim) (_ : Oriented a.U b h)
      (F : Family n) (B : Chord n → Set V), r + 2*(t+t+1) < b ∧ b ≤ d ∧ Matching F ∧ Q F ∧
        Ear.Routes h.rest (a.region l) (a.U.stop (r-1)) F B := by
  obtain ⟨D,c,l,v,F,B,m,q,e⟩ := w
  obtain ⟨h,o⟩ := c.nest.orient (r+2*(t+t+1)+1) (by omega) (by omega)
  exact ⟨D,c,_,l,v,h,o,F,B,by omega,by omega,m,q,
    outer_routes c ok v lo (by omega) (by omega) o e⟩

theorem free_thick (ok : Narrow G E T Z) (no : NoBiclique G Z t) (hs : 2*(t+t+1)+2 ≤ s)
    {κ g : ℕ} (wide : 2*((t+t)*(t+t))+1 ≤ g) (thick : 2*(t+t) ≤ κ) :
    a.Free s (Thick κ g) := by
  intro r lo hi w
  obtain ⟨D,c,b,l,v,h,o,F,B,rb,bd,m,⟨z,⟨q⟩⟩,e⟩ := w.outer (t := t) ok lo (by omega)
  exact (o.no_successive c.nest v (internal_no ok no) lo (by omega) bd m e wide thick).false q

theorem free_nested (ok : Narrow G E T Z) (no : NoBiclique G Z t) (hs : 2*(t+t+1)+2 ≤ s)
    {u : ℕ} (wide : PairGrid.needed (t+t) ≤ u) : a.Free s (Nested · u) := by
  intro r lo hi w
  obtain ⟨D,c,b,l,v,h,o,F,B,rb,bd,m,q,e⟩ := w.outer (t := t) ok lo (by omega)
  exact o.no_nested c.nest v (internal_no ok no) lo (by omega) bd m e wide q

theorem free_leap (ok : Narrow G E T Z) (no : NoBiclique G Z t) (hs : 2*(t+t+1)+2 ≤ s)
    {k l : ℕ} (jumps : Chord.jumpBound (t+t) ≤ k) (space : 8 ≤ l) :
    a.Free s (Leaping l k) := by
  intro r lo hi w
  obtain ⟨D,c,b,l₀,v,h,o,F,B,rb,bd,m,⟨A,C,left,right,q⟩,e⟩ := w.outer (t := t) ok lo (by omega)
  exact o.no_leap c.nest v (internal_no ok no) lo rb bd m e left right jumps space (.inl q)

/-- The empty matching is realized at every usable row. -/
theorem not_free_empty {Q : Family n → Prop} (q : Q ∅) (hd : s+2 ≤ d) : ¬ a.Free s Q := by
  intro h
  obtain ⟨D,c⟩ := a.cuts
  obtain ⟨l,v⟩ := c.nest.orient 1 (by omega) (by omega)
  exact h 1 le_rfl (by omega) ⟨D,c,l,v,∅,fun _ => ∅,⟨by simp,by simp⟩,q,⟨by simp,by simp⟩⟩

theorem thick_pos {κ g : ℕ} (hn : 0 < n) (hd : s+2 ≤ d) (h : a.Free s (Thick κ g)) :
    0 < g := by
  rcases Nat.eq_zero_or_pos g with rfl | pos
  · refine (not_free_empty ?_ hd h).elim
    exact ⟨⟨0,hn⟩,⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩⟩
  exact pos

theorem nested_pos {u : ℕ} (hn : 0 < n) (hd : s+2 ≤ d) (h : a.Free s (Nested · u)) :
    0 < u := by
  rcases Nat.eq_zero_or_pos u with rfl | pos
  · refine (not_free_empty ?_ hd h).elim
    exact ⟨⟨0,hn⟩,⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩
  exact pos

theorem leap_pos {k l : ℕ} (hn : 0 < n) (hd : s+2 ≤ d) (h : a.Free s (Leaping l k)) :
    0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · refine (not_free_empty ?_ hd h).elim
    refine ⟨∅,∅,by simp,by simp,⟨by simp,by simp⟩,by simp,⟨⟨0,hn⟩,⟨0,hn⟩,?_⟩,?_,by simp,by simp,
      fun _ => ⟨0,hn⟩,by simp,by simp⟩
    · intro p hp
      simp at hp
    intro p hp
    simp at hp
  exact pos

omit [Fintype V] in
/-- Lowering the order of a crooked transaction, down to four. -/
theorem _root_.GNRS.Ear.Crooked.lower {H : SimpleGraph V} {A : Set V} {m : ℕ} {f : Fin m → V}
    {j k : ℕ} (hj : 4 ≤ j) (jk : j ≤ k) (h : Ear.Crooked H A f k) : Ear.Crooked H A f j := by
  induction k, jk using Nat.le_induction with
  | base => exact h
  | succ k le ih => exact ih (h.reduce (by omega))

theorem Turbulent.lower {j k : ℕ} (hj : 4 ≤ j) (jk : j ≤ k) (h : a.Turbulent k) :
    a.Turbulent j := by
  obtain ⟨D,c,l,o,w⟩ := h
  exact ⟨D,c,l,o,w.lower hj jk⟩

/-- Root four of the paths on row eleven. Their crooked matching has a
cross on the gates of that row. -/
theorem Turbulent.cross {k : ℕ} (hk : 4 ≤ k) (hn : 10 ≤ n) (hd : s+13 ≤ d)
    (h : a.Turbulent k) : ¬ a.Free s (Nested · 1) := by
  intro free
  obtain ⟨D,c,l,o,w⟩ := h.lower le_rfl hk
  obtain ⟨t,v⟩ := c.nest.orient 11 (by omega) (by omega)
  obtain ⟨F,B,cr,card,e⟩ := o.rooted c.nest v (k := 4) (by omega) (by omega) (by omega)
    (by omega) le_rfl w
  have ne : F.Nonempty := Finset.card_pos.mp (by omega)
  refine free 11 (by omega) (by omega) ⟨D,c,t,v,F,B,cr.toMatching,cr.cross ne,?_,e.disjoint⟩
  intro p m
  have q := e.route p m
  exact ⟨q.sub,q.conn.mono fun x y adj => (show l.rest.Adj x.val y.val from adj).1.1,q.ends⟩

#print axioms Free.mono
#print axioms outer_routes
#print axioms Routed.outer
#print axioms free_thick
#print axioms free_nested
#print axioms free_leap
#print axioms not_free_empty
#print axioms thick_pos
#print axioms nested_pos
#print axioms leap_pos
#print axioms GNRS.Ear.Crooked.lower
#print axioms Turbulent.lower
#print axioms Turbulent.cross

end Active
end GNRS.Tiles
