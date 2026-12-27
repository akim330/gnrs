import Proofs.Combinatorics.GNRSChordPorts
import Proofs.Combinatorics.GNRSGridRouteBlocks

/-!
# Connecting the jump terminals to ordinary grid layers

At all positive depths reserve consecutive strips for each column.
Offset the cuts on the top by one strip so each column contains the
anchor of its own terminal. Thus vertical edges can attach the
terminals without using their otherwise occupied inner layer for
horizontal travel. The earlier grid-routing lemma on consecutive
blocks supplies connectivity and the horizontal edges.
-/

namespace GNRS.Bend.JumpBlocks
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {n q h : ℕ} {M : Family n}
  {o : Fin n} {f : Bool} {c d r s : ℕ} {u v : Bool}

/-- Top columns start at strips 0, 1, 3, 5, ... and bottom columns
at 0, 2, 4, 6, ... . Omitting the very last top strip is harmless. -/
private def cuts (q : ℕ) (u : Bool) : Blocks (2*q) (4*q) where
  cut c := 2*c - (if u then 1 else 0)
  inc _ _ := by split <;> omega
  bound := by omega

variable (S : JumpBlocks M o f q) (A : Annulus G M h)

/-- A component of a horizontal row at depth r+1. Depth zero of
the annulus is reserved for the terminals. -/
def layer (u : Bool) (c r : ℕ) :=
  {x | ∃ j : Fin (4*q), ((cuts q u).cut c ≤ j.val ∧ j.val < (cuts q u).cut (c+1)) ∧
    x ∈ S.tile A u j.val (r+1)}

/-- The designated strip of this column belongs to the block,
including at the first and last columns. -/
lemma layer_sub (u : Bool) (hc : c < 2*q) (r : ℕ) :
    S.tile A u (anchor u c) (r+1) ⊆ S.layer A u c r := by
  intro x hx
  refine ⟨⟨_,Bridges.anchor_lt u hc⟩,?_,hx⟩
  cases u <;> simp [cuts,anchor] <;> omega

private lemma chain (u : Bool) (hr : r+1 ≤ 2*h) (a b : Fin (4*q))
    (eq : a.val+1 = b.val) :
    Touch G (S.tile A u a.val (r+1)) (S.tile A u b.val (r+1)) := by
  rw [← eq]
  exact S.tile_horiz A _ (eq.trans_lt b.isLt) hr

lemma layer_conn (u : Bool) (hc : c < 2*q) (hr : r+1 ≤ 2*h) :
    (G.induce (S.layer A u c r)).Connected :=
  (cuts q u).connected (fun j => S.tile A u j.val (r+1))
    (fun j => S.tile_conn A u j.isLt hr) (S.chain A u hr) ⟨c,hc⟩

lemma layer_horiz (u : Bool) (hc : c+1 < 2*q) (hr : r+1 ≤ 2*h) :
    Touch G (S.layer A u c r) (S.layer A u (c+1) r) :=
  (cuts q u).touch (fun j => S.tile A u j.val (r+1)) (S.chain A u hr)
    ⟨c,by omega⟩ ⟨c+1,hc⟩ rfl

lemma layer_vert (u : Bool) (hc : c < 2*q) (hr : r+1 < 2*h) :
    Touch G (S.layer A u c r) (S.layer A u c (r+1)) :=
  (S.tile_vert A u (anchor u c) hr).mono (S.layer_sub A u hc _) (S.layer_sub A u hc _)

lemma layer_dis (hc : c < 2*q) (hd : d < 2*q)
    (hr : r+1 ≤ 2*h) (hs : s+1 ≤ 2*h) (ne : u ≠ v ∨ c ≠ d ∨ r ≠ s) :
    Disjoint (S.layer A u c r) (S.layer A v d s) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
  refine Set.disjoint_left.mp (S.tile_dis A a.isLt b.isLt hr hs ?_) hx hy
  by_cases uv : u = v
  · subst v
    right
    by_cases ab : a.val = b.val
    · have eq : a = b := Fin.ext ab
      subst b
      have cd := (cuts q u).unique (i := ⟨c,hc⟩) (j := ⟨d,hd⟩) (a := a) ha hb
      have : c = d := congrArg Fin.val cd
      simp [this] at ne
      exact .inr (by omega)
    · exact .inl ab
  · exact .inl uv

namespace Ports
variable {S A} (P : S.Ports A)

/-- On the innermost row adjoin the terminal to its block. -/
def cell (u : Bool) (c r : ℕ) :=
  S.layer A u c r ∪ {x | r = 0 ∧ x ∈ P.port u c}

lemma sub_layer (u : Bool) (c r : ℕ) : S.layer A u c r ⊆ P.cell u c r :=
  Set.subset_union_left

lemma sub_port (u : Bool) (c : ℕ) : P.port u c ⊆ P.cell u c 0 :=
  fun _ h => .inr ⟨rfl,h⟩

/-- Attach the terminal at its anchor by a vertical edge. -/
lemma cell_conn (u : Bool) (hc : c < 2*q) (hr : r+1 ≤ 2*h) :
    (G.induce (P.cell u c r)).Connected := by
  have con := S.layer_conn A u hc hr
  by_cases eq : r = 0
  · subst r
    have e := (S.tile_vert A u (anchor u c) (r := 0) (by omega)).mono
      (P.sub u c hc) (S.layer_sub A u hc 0)
    obtain ⟨x,hx,y,hy,adj⟩ := e
    rw [show P.cell u c 0 = S.layer A u c 0 ∪ P.port u c by ext; simp [cell]]
    exact connected_induce_union con.preconnected (P.conn u c hc).preconnected hy hx adj.symm
  · rw [show P.cell u c r = S.layer A u c r by ext; simp [cell,eq]]
    exact con

/-- At positive depth all tiles avoid all the inner terminals,
even when the latter contain external bridges. -/
lemma cell_dis (hc : c < 2*q) (hd : d < 2*q)
    (hr : r+1 ≤ 2*h) (hs : s+1 ≤ 2*h) (ne : u ≠ v ∨ c ≠ d ∨ r ≠ s) :
    Disjoint (P.cell u c r) (P.cell v d s) := by
  apply Set.disjoint_left.mpr
  rintro x (hx | ⟨rfl,hx⟩) (hy | ⟨rfl,hy⟩)
  · exact Set.disjoint_left.mp (S.layer_dis A hc hd hr hs ne) hx hy
  · obtain ⟨j,_,h⟩ := hx
    exact Set.disjoint_left.mp (P.fresh v u d _ _ hd j.isLt (Nat.succ_pos _) hr) hy h
  · obtain ⟨j,_,h⟩ := hy
    exact Set.disjoint_left.mp (P.fresh u v c _ _ hc j.isLt (Nat.succ_pos _) hs) hx h
  · exact Set.disjoint_left.mp (P.dis u v c d hc hd (by simpa using ne)) hx hy

lemma cell_horiz (u : Bool) (hc : c+1 < 2*q) (hr : r+1 ≤ 2*h) :
    Touch G (P.cell u c r) (P.cell u (c+1) r) :=
  (S.layer_horiz A u hc hr).mono (P.sub_layer _ _ _) (P.sub_layer _ _ _)

lemma cell_vert (u : Bool) (hc : c < 2*q) (hr : r+1 < 2*h) :
    Touch G (P.cell u c r) (P.cell u c (r+1)) :=
  (S.layer_vert A u hc hr).mono (P.sub_layer _ _ _) (P.sub_layer _ _ _)

#print axioms cuts
#print axioms layer
#print axioms layer_sub
#print axioms chain
#print axioms layer_conn
#print axioms layer_horiz
#print axioms layer_vert
#print axioms layer_dis
#print axioms cell
#print axioms sub_layer
#print axioms sub_port
#print axioms cell_conn
#print axioms cell_dis
#print axioms cell_horiz
#print axioms cell_vert

end Ports
end GNRS.Bend.JumpBlocks
