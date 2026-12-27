import Proofs.Combinatorics.GNRSStripGuard

/-!
# A candidate strip in a buffered mesh window

All initial bars, guards and old terminals lie in central marks.
The first-buffer columns are the fringes. The original marked data
can therefore be fixed before screening. Only the graph in which
to test for a cross depends on the actual deletion set.
-/

noncomputable section
namespace GNRS.Strip.Belt
open SimpleGraph Disc Ear Set List

variable {V : Type*} {G : SimpleGraph V} {S Z : Set V} {p w h k n : ℕ}
    (M : Belt G S p w h k) (U : Blocks w n) (i : Fin n)

/-- All central cells of the first-buffer interval. -/
def markedArea := S ∩ (M.layers U).zone 1 i

/-- The chosen local graph consists of this marked area and
all reachable unmarked vertices in the residual society. -/
def area (Z : Set V) := domain G S Z (M.layers U) i

/-- The cells just outside the core are the extreme columns of
the area. They are kept disjoint from all guards on their end. -/
def fringe (s : Bool) := M.cell (if s then U.right i + 1 else U.left i - 1) k

lemma fringe_valid (s : Bool) : (if s then U.right i + 1 else U.left i - 1) < w := by
  have first := U.ordered i
  have last := U.stop i
  split <;> omega

lemma fringe_conn (s : Bool) : (G.induce (M.fringe U i s)).Connected :=
  M.conn (fringe_valid U i s) (by have := M.below; omega)

lemma fringe_sub (s : Bool) : M.fringe U i s ⊆ M.markedArea U i := by
  have le := U.ordered i
  exact subset_inter (M.inside (fringe_valid U i s))
    (M.cells U (by split <;> omega) (by split <;> omega))

lemma available_cell {x : ℕ} (a : U.left i-2 ≤ x) (b : x ≤ U.right i+2) :
    M.cell x k ⊆ available G S Z (M.layers U) i := by
  have last := U.stop i
  have dn := M.below
  have hx : x < w := by omega
  exact fun _ m => .inr ⟨M.inside hx m,x,hx,k,by omega,m,by omega,b,by omega,by omega⟩

/-- Original data for the two stable cuts, restricted to the
marked part of the first buffer. -/
structure Window (d : Corners V) (B : Bool × Fin 4 → Set V) (X Y : Set V) : Prop where
  nd : d.rim.Nodup
  inside : nodes d.rim ⊆ M.markedArea U i
  core : d.seams ⊆ (M.layers U).zone 0 i
  wall : Wall G (M.markedArea U i) d B X Y
  separate : ∀ s j l, j ≠ l → Disjoint (B (s,j)) (B (s,l))
  off : ∀ s j, Disjoint (B (s,j)) (M.fringe U i s)
  order : ∀ s j, ∃ a ∈ B (s,j), ∃ b ∈ B (s,j), ∃ x ∈ M.fringe U i s, [a,x,b] <+ d.tip s

variable {M U i} {d : Corners V} {B : Bool × Fin 4 → Set V} {X Y : Set V}

lemma Quiet.has (q : M.Quiet U Z i) : M.markedArea U i ⊆ M.area U i Z :=
  fun _ m => domain_of_mem q.clean m.1 m.2

lemma Window.wall_in (q : M.Quiet U Z i) (v : M.Window U i d B X Y) :
    Wall G (M.area U i Z) d B X Y :=
  { v.wall with
    right := { v.wall.right with sub := v.wall.right.sub.trans q.has }
    left := { v.wall.left with sub := v.wall.left.sub.trans q.has }
    inside := fun j => (v.wall.inside j).trans q.has }

lemma Window.guard (q : M.Quiet U Z i) (v : M.Window U i d B X Y) :
    Guard G (M.area U i Z) d B (M.fringe U i) :=
  ⟨(v.wall_in q).inside,v.wall.arms,fun s => (M.fringe_sub U i s).trans q.has,
    M.fringe_conn U i,v.separate,v.off,v.order⟩

/-- The four guards at either end keep every marked vertex of
the relevant connection in the core. A first-buffer jump is now
the only possible way to leave the local domain. -/
theorem Window.safe [Finite V] (q : M.Quiet U Z i) (v : M.Window U i d B X Y)
    (clear : Clear G (M.area U i Z) d.rim) :
    Safe G (S \ Z) (M.area U i Z) d.seams B := by
  intro A sub conn hit C size block
  have misses := (v.guard q).misses clear sub conn hit size block
  obtain ⟨z,az,m⟩ := hit
  refine fun _ u _ h => domain_closed q.clean sub conn ⟨z,az,v.core m⟩ ?_ u h
  rintro y ⟨ay,t⟩
  obtain ⟨x,le,ge,h⟩ := M.dom_mark U (sub ay) t
  have left : x ≠ U.left i - 1 := by
    rintro rfl
    exact Set.disjoint_left.mp (misses false) ay h
  have right : x ≠ U.right i + 1 := by
    rintro rfl
    exact Set.disjoint_left.mp (misses true) ay h
  exact M.core_cell U (by omega) (by omega) h

theorem Window.piece [Finite V] (q : M.Quiet U Z i) (v : M.Window U i d B X Y)
    (clear : Clear G (M.area U i Z) d.rim) :
    ∃ A T P Q F, Piece G (S \ Z) (M.area U i Z) d A T P Q F :=
  (v.wall_in q).piece (domain_sub _ _ _ _ _) (v.inside.trans q.has) v.nd clear (v.safe q clear)

#print axioms markedArea
#print axioms area
#print axioms fringe
#print axioms fringe_valid
#print axioms fringe_conn
#print axioms fringe_sub
#print axioms available_cell
#print axioms Window
#print axioms Quiet.has
#print axioms Window.wall_in
#print axioms Window.guard
#print axioms Window.safe
#print axioms Window.piece
end GNRS.Strip.Belt
