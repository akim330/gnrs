import Proofs.Combinatorics.GNRSCylinderAvailable
import Proofs.Combinatorics.GNRSChannelAnnulusReady

/-!
# The graph used for a strip search

Use the exact society at a, together with edges for its wings up
to the testing row b. Pay special attention to edges with both
ends on wheel a. One cannot in general give both sides all chords
of that wheel. Every step of every spoke survives the restriction.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

namespace Oriented
open Channel
variable {U : Channel P n d} {b q : ℕ}
  {h : Halo G Z K R D₀ (U.wheel b).rim}
  (u : Nest G Z K R D₀ U) (o : Oriented U b h)
variable {l : Halo G Z K R D₀ (U.wheel a).rim}
  (v : Oriented U a l)

include u v

lemma later_row (ha : 1 ≤ a) (ar : a < r) (rd : r ≤ d) :
    Disjoint (nodes (U.wheel r).rim) l.society := by
  apply Set.disjoint_left.mpr
  intro x m s
  exact (l.society_iff.mp s).elim
    (fun k => k (v.behind u ha ar.le rd m)) (v.after r ar rd _ m).1

lemma later_middle (ha : 1 ≤ a) (ar : a ≤ r) (rd : r < d) (i) :
    Disjoint (nodes (U.mid r i)) l.society := by
  apply Set.disjoint_left.mpr
  intro x m s
  exact (l.society_iff.mp s).elim
    (fun k => k (v.mid_core u ha ar rd i m)) (v.outward ar rd i _ m).1

lemma ready (ha : 1 ≤ a) (room : a+q ≤ d) : U.Ready l.society a q := by
  refine ⟨ha,room,fun _ m => l.in_society m,?_⟩
  rintro x ⟨⟨r,ar,rd,m⟩|⟨r,ar,rd,j,m⟩,s⟩
  · rcases ar.eq_or_lt with rfl | lt
    · exact m
    exact (Set.disjoint_left.mp (v.later_row u ha lt (by omega)) m s).elim
  exact (Set.disjoint_left.mp (v.later_middle u ha ar (by omega) j) m s).elim

include o

lemma wheel_graph (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) (hr : 1 ≤ r)
    (rb : r < b) : Circuit (h.envelope l) (U.wheel r).rim := by
  have c := (U.wheel r).circuit
  refine ⟨c.nd,c.long,?_⟩
  intro x y e
  rcases lt_trichotomy r a with lt|rfl|lt
  · exact l.admitted h (l.use (v.before _ lt) (u.near _ hr (by omega)) e.left (c.edge e))
  · exact l.admitted h (l.circuit.edge e)
  exact l.open_edge h (h.use (o.before _ rb) (u.near _ hr (by omega)) e.left (c.edge e))
    (Set.disjoint_left.mp (v.later_row u ha lt (by omega)) e.left)

lemma path_graph (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) (hr : 1 ≤ r)
    (rb : r < b) (i : Fin n) :
    Line (h.envelope l) (U.start r i) (U.stop r i)
      (Depth.segment (U.start r i) (U.mid r i) (U.stop r i)) := by
  have rd : r < d := by omega
  have p := U.path _ rd i
  refine ⟨p.first,p.last,p.chain.imp_of_mem_imp ?_,p.nd⟩
  have place (x) (m : x ∈ Depth.segment (U.start r i) (U.mid r i) (U.stop r i)) :
      x ∈ U.column r (r+1) i ∨ x = U.stop r i := by
    simp only [Depth.segment,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
    rcases m with rfl|a|e
    · exact .inl ⟨_,le_rfl,by omega,.inl (U.first _ rd i)⟩
    · exact .inl ⟨_,le_rfl,by omega,.inr a⟩
    exact .inr e
  have localize {c : ℕ} {j : Halo G Z K R D₀ (U.wheel c).rim}
      (w : Oriented U c j) (rc : r < c) (cd : c ≤ d)
      (x y) (m : x ∈ Depth.segment (U.start r i) (U.mid r i) (U.stop r i))
      (n : y ∈ Depth.segment (U.start r i) (U.mid r i) (U.stop r i))
      (e : P.Adj x y) : j.rest.Adj x y := by
    rcases place x m with z|rfl
    · exact w.column_edge u hr rc cd z e
    rcases place y n with z|rfl
    · exact (w.column_edge u hr rc cd z e.symm).symm
    exact (e.ne rfl).elim
  intro x y m n e
  by_cases lt : r < a
  · exact l.admitted h (localize v lt (by omega) x y m n e)
  have one (z) (k : z ∈ Depth.segment (U.start r i) (U.mid r i) (U.stop r i))
      (s : z ∈ l.society) : z = U.start r i := by
    simp only [Depth.segment,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at k
    rcases k with t|t|rfl
    · exact t
    · exact (Set.disjoint_left.mp (v.later_middle u ha (by omega) rd i) t s).elim
    exact (Set.disjoint_left.mp (v.later_row u ha (by omega : a < r+1) rd)
      ((U.wheel _).sub i (U.last _ rd i)) s).elim
  exact .inr ⟨localize o rb bd x y m n e,fun f =>
    e.ne ((one x m f.2.1).trans (one y n f.2.2).symm)⟩

/-- A whole host channel starting in any positive row and ending
strictly before the outermost testing circuit. -/
theorem available (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d)
    (hr : 1 ≤ r) (room : r+q < b) : U.Available (h.envelope l) r q :=
  ⟨by omega,fun _ _ _ => o.wheel_graph u v ha ab bd (by omega) (by omega),
    fun _ _ _ => o.path_graph u v ha ab bd (by omega) (by omega)⟩

#print axioms later_row
#print axioms later_middle
#print axioms ready
#print axioms wheel_graph
#print axioms path_graph
#print axioms available

end Oriented
end GNRS.Flat
