import Proofs.Combinatorics.GNRSClosingExitRooms
import Proofs.Combinatorics.GNRSFanStep15
import Proofs.Combinatorics.GNRSFanCuts

/-!
# A cut of prescribed order around one vertex of an active cell

This is the form of KTW Step 15 used for the exits. Let y be a vertex
of the cell before the near rim, joined to that rim. Inside row r there
is a connected set N around y whose boundary X has exactly k vertices,
and the vertices of X start k disjoint connected sets that end on the
gates of row r and otherwise avoid N.

Only one edge at the deleted vertex z is used, the edge to y. All other
neighbours of z are irrelevant. In particular there is no fan with two
arms, and the argument of Step 15 always gives a cut.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {C Z : Set V} {M : List V} {n d r k : ℕ}

/-- The search graph: the part of the cell inside row r with its gates,
and one edge from z to y. -/
def search (E : SimpleGraph V) (C R : Set V) (z y : V) : SimpleGraph V :=
  internal (internal E C) R ⊔ edge z y

omit [Fintype V] in
theorem search_off {R : Set V} {z y p q : V} (e : (search E C R z y).Adj p q) (hp : p ≠ z)
    (hq : q ≠ z) : (internal E C).Adj p q ∧ p ∈ R ∧ q ∈ R := by
  rcases e with e | e
  · exact e
  rcases (edge_adj ..).mp e with ⟨⟨h,_⟩ | ⟨_,h⟩,_⟩
  · exact (hp h).elim
  exact (hq h).elim

omit [Fintype V] in
/-- The vertex z has only one neighbour. -/
theorem search_leaf {R : Set V} {z y q : V} (hz : z ∉ C) (e : (search E C R z y).Adj z q) :
    q = y := by
  rcases e with e | e
  · exact (hz e.1.2.1).elim
  rcases (edge_adj ..).mp e with ⟨⟨_,h⟩ | ⟨h,h'⟩,_⟩
  · exact h
  exact h'.trans h

omit [Fintype V] in
theorem search_reach {R B : Set V} {z y p q : V} (sub : B ⊆ R)
    (c : ((internal E C).induce B).Connected) (hp : p ∈ B) (hq : q ∈ B) :
    (search E C R z y).Reachable p q := by
  obtain ⟨w⟩ := c.preconnected ⟨p,hp⟩ ⟨q,hq⟩
  let e : (internal E C).induce B →g search E C R z y :=
    ⟨Subtype.val,fun {u v} h => .inl ⟨h,sub u.property,sub v.property⟩⟩
  exact ⟨w.map e⟩

omit [Fintype V] in
/-- Remove the first vertex z of a path. The rest starts at y and uses
only edges of the cell. -/
theorem search_tail {R : Set V} {z y v : V} (hz : z ∉ C) (hy : y ∈ R)
    (q : (search E C R z y).Walk z v) (path : q.IsPath) (ne : v ≠ z) :
    ∃ B : Set V, B ⊆ {u | u ∈ q.support} ∧ z ∉ B ∧ ((internal E C).induce B).Connected ∧
      y ∈ B ∧ v ∈ B ∧ B ⊆ R := by
  cases q with
  | nil => exact (ne rfl).elim
  | cons e p =>
    obtain rfl := (search_leaf hz e).symm
    have off : z ∉ p.support := ((Walk.cons_isPath_iff ..).mp path).2
    refine ⟨{u | u ∈ p.support},fun u hu => by simp [Walk.support_cons,show u ∈ p.support from hu],
      off,?_,p.start_mem_support,p.end_mem_support,?_⟩
    · refine p.connected_induce_support.mono fun u w h => ?_
      exact (search_off h (ne_of_mem_of_not_mem u.property off)
        (ne_of_mem_of_not_mem w.property off)).1
    intro u hu
    by_cases eq : u = y
    · exact eq ▸ hy
    -- Any other vertex of the path has an edge of the path.
    have c := p.connected_induce_support
    have nt : Nontrivial {u | u ∈ p.support} :=
      ⟨⟨u,hu⟩,⟨_,p.start_mem_support⟩,fun h => eq (congrArg Subtype.val h)⟩
    obtain ⟨w,h⟩ := c.preconnected.exists_adj_of_nontrivial ⟨u,hu⟩
    exact (search_off h (ne_of_mem_of_not_mem hu off)
      (ne_of_mem_of_not_mem w.property off)).2.1

namespace Active
variable (b : Active E C Z M n d) {D : Column.Rotation b.P}
  {l : Halo (internal E C) Z b.K (nodes b.L) D (b.U.wheel r).rim} (o : Oriented b.U r l)

/-- The vertices before the near rim, and the rim itself, are strictly
inside every row. -/
theorem outer_free {x : V} (h : x ∉ b.K ∨ x ∈ nodes b.L) : x ∉ l.core :=
  fun m => h.elim (fun no => no m.1) (l.near m).2

include o in
/-- A connected set of the cell which starts before the near rim and
misses wheel r stays inside row r. -/
theorem outer_stay (live : ∀ ⦃x y⦄, (internal E C).Adj x y → x ∉ Z) {B : Set V} {x : V}
    (c : ((internal E C).induce B).Connected) (hx : x ∈ B) (h : x ∉ b.K ∨ x ∈ nodes b.L)
    (off : Disjoint (nodes (b.U.wheel r).rim) B) : B ⊆ l.coreᶜ := by
  have _ := o
  exact l.block c ⟨x,hx,fun m => h.elim (fun no => no m.1) m.2⟩ (fun _ _ e => ⟨e,live e⟩) off

include o in
/-- The near rim is joined to a gate of row r inside that row. -/
theorem rim_reach (hr : 1 ≤ r) (rd : r ≤ d) (pos : 0 < n) {z y u : V} (hu : u ∈ nodes b.L) :
    ∃ p ∈ Set.range (b.U.stop (r-1)),
      (search E C (b.region l) z y).Reachable u p := by
  have up {B : Set V} (h : (b.P.induce B).Connected) : ((internal E C).induce B).Connected :=
    h.mono fun _ _ e => b.real e
  obtain ⟨w,hw,h0⟩ := b.crossing.first
  let x : Fin n := ⟨0,pos⟩
  have s0 : b.U.start 0 x ∈ nodes (b.U.wheel 0).rim :=
    (b.U.wheel 0).sub _ (b.U.first 0 (by omega) x)
  refine ⟨_,⟨x,rfl⟩,?_⟩
  have first : (search E C (b.region l) z y).Reachable u w :=
    search_reach (fun v m => .inl (b.outer_free (l := l) (.inr m))) (up b.casing.outer) hu hw
  have second : (search E C (b.region l) z y).Reachable w (b.U.start 0 x) :=
    search_reach (fun v m => .inl (l.free (o.before 0 (by omega)) m))
      (up (b.U.wheel 0).circuit.connected) h0 s0
  have third : (search E C (b.region l) z y).Reachable (b.U.start 0 x) (b.U.stop (r-1) x) :=
    search_reach (b.arm_region o rd 0 x) (b.arm_conn (by omega) rd x)
      (.inr ⟨0,le_rfl,by omega,.inl (b.U.first 0 (by omega) x)⟩) (.inl rfl)
  exact first.trans (second.trans third)

end Active

#print axioms search_tail
#print axioms Active.outer_stay
#print axioms Active.rim_reach
end GNRS.Tiles
