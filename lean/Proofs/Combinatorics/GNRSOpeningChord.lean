import Proofs.Combinatorics.GNRSGluingMarks
import Proofs.Combinatorics.GNRSSurgeryShapeStrip

/-!
# Chords of the first wheel in the annulus

An edge of the protected ring may join two distant gates of wheel c.
It cannot separate two other columns, since these are joined by the
next wheel. We also show that three marked vertices determine the order
of their columns, up to rotation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles.Splitting
open SimpleGraph List Disc Column Depth Round Flat Flat.Channel Bend

section Order
variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {L M : List V} {p q r : V}

theorem offset_iff (o i j : Fin n) : offset o i < offset o j ↔ clock o i < clock o j := by
  have h (x : Fin n) : o.val ≤ clock o x := by unfold clock; split <;> omega
  have := h i
  have := h j
  unfold offset
  omega

/-- The two cyclic orders of three entries exclude each other. -/
theorem swap_once (nd : L.Nodup) (rot : L ~r M) (x : [p,q,r] <+ L) (y : [q,p,r] <+ M) :
    False := by
  obtain ⟨A,B,rfl,hA,hB⟩ :=
    (List.append_sublist_iff (l₁ := [q,p]) (l₂ := [r]) (r := M)).mp (by simpa using y)
  refine turn_once nd (rot.trans (List.isRotated_append (l := A) (l' := B))) x ?_
  simpa using hB.append hA

/-- Three vertices of different blocks, met in this order on the rim. -/
theorem wheel_order (W : Wheel G n) (o : Fin n) {i j k : Fin n} (rot : W.rim ~r L)
    (x : [p,q,r] <+ L) (hp : p ∈ W.block i) (hq : q ∈ W.block j) (hr : r ∈ W.block k)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    offset o i < offset o j ∧ offset o j < offset o k ∨
    offset o j < offset o k ∧ offset o k < offset o i ∨
    offset o k < offset o i ∧ offset o i < offset o j := by
  have inj {a b : Fin n} (e : offset o a = offset o b) : a = b := by
    rw [← spin_offset o a,e,spin_offset]
  have a : offset o i ≠ offset o j := fun e => ij (inj e)
  have b : offset o j ≠ offset o k := fun e => jk (inj e)
  have c : offset o i ≠ offset o k := fun e => ik (inj e)
  have nd := rot.nodup_iff.mp W.neat
  have run := rot.symm.trans (W.rotation o)
  by_contra bad
  -- The other three orders are the odd ones.
  rcases (by omega : (offset o j < offset o i ∧ offset o i < offset o k) ∨
    (offset o i < offset o k ∧ offset o k < offset o j) ∨
    (offset o k < offset o j ∧ offset o j < offset o i)) with h|h|h
  · exact swap_once nd run x (marks_three W o h.1 h.2 hq hp hr)
  · have m := marks_three W o h.1 h.2 hp hr hq
    -- Move p to the end: the order becomes r, q, p.
    obtain ⟨A,B,e,hA,hB⟩ :=
      (List.append_sublist_iff (l₁ := [p]) (l₂ := [r,q]) (r := W.run o 0 n)).mp (by simpa using m)
    rw [e] at run
    refine turn_once nd (run.trans (List.isRotated_append (l := A) (l' := B))) x ?_
    simpa using hB.append hA
  exact turn_once nd run x (marks_three W o h.1 h.2 hr hq hp)

end Order

section Chord
variable {V : Type*} [Fintype V] {n d c : ℕ} {G P : SimpleGraph V} {K Z R : Set V}
  {D : Column.Rotation P} {L : List V}

/-- A connected set of the disk with at most one vertex on the rim
uses no edge of the rim. -/
theorem closed_conn (h : Halo G Z K R D L) {A : Set V} {v : V} (sub : A ⊆ h.core)
    (con : (P.induce A).Connected) (one : ∀ x ∈ A, x ∈ L → x = v) :
    (h.closed.induce A).Connected := by
  refine con.mono fun x y e => ?_
  have e : P.Adj x.val y.val := e
  by_cases m : x.val ∈ L
  · refine (h.closed_end (sub y.2) (fun k => ?_) e.symm).symm
    exact e.ne ((one _ x.2 m).trans (one _ y.2 k).symm)
  exact h.closed_end (sub x.2) m e

variable {U : Channel P n d} {h : Halo G Z K R D (U.wheel c).rim}

/-- No edge on the closed side joins two gates which separate the
columns i and j. These columns meet on the next wheel. -/
theorem no_chord (u : Nest G Z K R D U) (o : Oriented U c h) (hc : 1 ≤ c) (cd : c < d)
    (z : Fin n) {i j x y : Fin n} (ix : offset z i < offset z x) (xj : offset z x < offset z j)
    (out : offset z y < offset z i ∨ offset z j < offset z y) :
    ¬ h.closed.Adj (U.stop (c-1) x) (U.stop (c-1) y) := by
  intro e
  let leg (t : Fin n) := nodes (Depth.segment (U.start c t) (U.mid c t) (U.stop c t))
  have rim : nodes (U.wheel (c+1)).rim ⊆ h.core := o.behind u hc (by omega) (by omega)
  have far : Disjoint (nodes (U.wheel (c+1)).rim) (nodes (U.wheel c).rim) :=
    U.apart _ (by omega) _ (by omega) (by omega)
  have legs (t) : leg t ⊆ h.core := by
    intro v m
    simp only [leg,Depth.segment,mem_nodes,mem_cons,mem_append,not_mem_nil,or_false] at m
    rcases m with rfl|m|rfl
    · exact h.rim ((U.wheel c).sub t (U.first c cd t))
    · exact o.mid_core u hc le_rfl cd t m
    exact rim ((U.wheel (c+1)).sub t (U.last c cd t))
  have one (t) : ∀ v ∈ leg t, v ∈ (U.wheel c).rim → v = U.start c t := by
    intro v m l
    simp only [leg,Depth.segment,mem_nodes,mem_cons,mem_append,not_mem_nil,or_false] at m
    rcases m with rfl|m|rfl
    · rfl
    · exact (Set.disjoint_left.mp (U.clear c cd t c (by omega)) m l).elim
    exact (Set.disjoint_left.mp far ((U.wheel (c+1)).sub t (U.last c cd t)) l).elim
  have lc (t) := closed_conn h (legs t) (U.path c cd t).conn (one t)
  have wc : (h.closed.induce (nodes (U.wheel (c+1)).rim)).Connected :=
    closed_conn h (v := U.start c i) rim (U.wheel (c+1)).circuit.connected
      fun v m l => (Set.disjoint_left.mp far m l).elim
  have last (t) : U.stop c t ∈ leg t := (U.path c cd t).finish
  have join := induce_union_connected (lc i).preconnected wc.preconnected
    ⟨_,last i,(U.wheel (c+1)).sub i (U.last c cd i)⟩
  have all := induce_union_connected join.preconnected (lc j).preconnected
    ⟨_,.inr ((U.wheel (c+1)).sub j (U.last c cd j)),last j⟩
  have pair : (h.closed.induce ({U.stop (c-1) x,U.stop (c-1) y} : Set V)).Connected :=
    induce_pair_connected_of_adj e
  have gate (t) : U.stop (c-1) t ∈ (U.wheel c).block t := U.stop_block hc (by omega) t
  have ne {s t : Fin n} (l : offset z s ≠ offset z t) : s ≠ t := fun q => l (congrArg _ q)
  -- A gate of another column is not on the leg.
  have off {s t : Fin n} (l : s ≠ t) : U.stop (c-1) s ∉ leg t := by
    intro m
    have q := one t _ m ((U.wheel c).sub s (gate s))
    exact Set.disjoint_left.mp ((U.wheel c).apart s t l) (gate s) (q ▸ U.first c cd t)
  have dis : Disjoint ({U.stop (c-1) x,U.stop (c-1) y} : Set V)
      ((leg i ∪ nodes (U.wheel (c+1)).rim) ∪ leg j) := by
    have base (t) (hi : t ≠ i) (hj : t ≠ j) :
        U.stop (c-1) t ∉ (leg i ∪ nodes (U.wheel (c+1)).rim) ∪ leg j := by
      rintro ((m|m)|m)
      · exact off hi m
      · exact Set.disjoint_left.mp far m ((U.wheel c).sub t (gate t))
      exact off hj m
    rw [Set.disjoint_left]
    rintro v (rfl|rfl)
    · exact base x (ne (by omega)) (ne (by omega))
    exact base y (ne (by omega)) (ne (by omega))
  have clear : Clear h.closed h.core (U.wheel c).rim := by
    have := h.disk.plane.clear
    rwa [List.ofFn_get] at this
  have clear := clear.rotated ((U.wheel c).rotation z)
  have first (t) : U.start c t ∈ leg t := (U.path c cd t).start
  have sub : ({U.stop (c-1) x,U.stop (c-1) y} : Set V) ⊆ h.core := by
    rintro v (rfl|rfl)
    · exact h.rim ((U.wheel c).sub x (gate x))
    exact h.rim ((U.wheel c).sub y (gate y))
  have sub' : (leg i ∪ nodes (U.wheel (c+1)).rim) ∪ leg j ⊆ h.core :=
    Set.union_subset (Set.union_subset (legs i) rim) (legs j)
  rcases out with l|l
  · have m := marks (U.wheel c) z
      [(y,U.stop (c-1) y),(i,U.start c i),(x,U.stop (c-1) x),(j,U.start c j)]
      (by simp; omega) (by simp [gate,U.first c cd])
    exact clear (by simpa using m) ⟨_,_,sub,sub',pair,all,dis,by simp,by simp,
      .inl (.inl (first i)),.inr (first j)⟩
  have m := marks (U.wheel c) z
    [(i,U.start c i),(x,U.stop (c-1) x),(j,U.start c j),(y,U.stop (c-1) y)]
    (by simp; omega) (by simp [gate,U.first c cd])
  exact clear (by simpa using m) ⟨_,_,sub',sub,all,pair,dis.symm,
    .inl (.inl (first i)),.inr (first j),by simp,by simp⟩

end Chord

#print axioms offset_iff
#print axioms swap_once
#print axioms wheel_order
#print axioms closed_conn
#print axioms no_chord
end GNRS.Tiles.Splitting
