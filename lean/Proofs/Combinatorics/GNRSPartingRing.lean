import Proofs.Combinatorics.GNRSPartingSelect
import Proofs.Combinatorics.GNRSTilesActiveCuts

/-!
# The ring outside one row of a protected ring

Cut a protected ring at row r. The closed part between row r and the
bare rim is again a planar ring, biconnected by the choice of the cut.
Rows r to r+q of the old channel only use edges of this part. The new
channel may also omit columns. It still crosses the new ring, since the
old connection from the last row to the bare rim avoids row r.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} [Fintype V] {G P : SimpleGraph V} {Z K R : Set V} {n d r q : ℕ}
  {D : Column.Rotation P} {L : List V} {x y : V}

/-- Between core vertices, only edges inside the circuit L can be missing. -/
theorem Halo.sheet_use (h : Halo G Z K R D L) (conn : Tiles.Biconnected P K)
    (hx : x ∈ h.core) (hy : y ∈ h.core) (off : x ∉ L ∨ y ∉ L) (e : P.Adj x y) :
    (h.sheet conn).graph.Adj x y := by
  rw [h.sheet_adj conn]
  rcases off with a|a
  · exact .inl (h.closed_end hx a e)
  exact .inl (h.closed_end hy a e.symm).symm

namespace Oriented
variable {U : Channel P n d} {h : Halo G Z K R D (U.wheel r).rim}

/-- All rows from r on use edges of the closed part. -/
theorem sheet_available (o : Oriented U r h) (u : Nest G Z K R D U)
    (conn : Tiles.Biconnected P K) (hr : 1 ≤ r) (room : r+q ≤ d) :
    U.Available (h.sheet conn).graph r q := by
  refine ⟨room,?_,?_⟩
  · intro i ri iq
    have c := (U.wheel i).circuit
    refine ⟨c.nd,c.long,fun x y e => ?_⟩
    have core := o.behind u hr ri (by omega)
    rcases ri.eq_or_lt with rfl|lt
    · exact (h.sheet_adj conn).mpr (.inr (.inl e))
    exact h.sheet_use conn (core e.left) (core e.right)
      (.inl (o.after i lt (by omega) x e.left).1) (c.edge e)
  intro i ri iq j
  have p := U.path i (by omega) j
  refine ⟨p.first,p.last,p.chain.imp_of_mem_imp ?_,p.nd⟩
  -- Only the initial vertex of a radial path can lie on row r.
  have place (z) (m : z ∈ Depth.segment (U.start i j) (U.mid i j) (U.stop i j)) :
      z ∈ h.core ∧ (z = U.start i j ∨ z ∉ (U.wheel r).rim) := by
    simp only [Depth.segment,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
    rcases m with rfl|m|rfl
    · exact ⟨o.behind u hr ri (by omega) ((U.wheel i).sub j (U.first i (by omega) j)),.inl rfl⟩
    · exact ⟨o.mid_core u hr ri (by omega) j m,.inr (o.outward ri (by omega) j z m).1⟩
    have on := (U.wheel (i+1)).sub j (U.last i (by omega) j)
    exact ⟨o.behind u hr (by omega) (by omega) on,.inr (o.after (i+1) (by omega) (by omega) _ on).1⟩
  intro x y mx my e
  obtain ⟨a,b⟩ := place x mx
  obtain ⟨c,f⟩ := place y my
  refine h.sheet_use conn a c ?_ e
  rcases b with rfl|b
  · rcases f with rfl|f
    · exact (e.ne rfl).elim
    exact .inr f
  exact .inl b

end Oriented

namespace Halo
variable (h : Halo G Z K R D L) (conn : Tiles.Biconnected P K) {A : Set V}

/-- A connected set which misses L and has a point in the core stays
there and uses only edges of the closed part. -/
theorem stay_core (c : (P.induce A).Connected) (off : Disjoint A (nodes L))
    (hx : x ∈ A) (hc : x ∈ h.core) :
    A ⊆ h.core ∧ ((h.sheet conn).graph.induce A).Connected := by
  have away {z} (m : z ∈ A) : z ∉ L := Set.disjoint_left.mp off m
  have sub : A ⊆ h.core := fun y hy =>
    Disc.propagate (P := fun z => z ∈ h.core) c hx hc
      (fun _ hu _ _ e a => h.core_step a (away hu) e) hy
  exact ⟨sub,c.mono fun x y e => h.sheet_use conn (sub x.property) (sub y.property)
    (.inl (away x.property)) e⟩

end Halo
end GNRS.Flat

namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Set

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z : Set V}
  {n d r q m : ℕ}

namespace Active
variable (a : Active E T Z M n d) {D : Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim}

/-- The last old rows still lead to the bare rim, even if the new
channel stops at row r+q before the last one. -/
theorem outer_bridge (b : a.Cuts D) (o : Oriented a.U r h) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (room : r+q ≤ d) :
    ∃ B : Set V, B ⊆ h.core ∧ ((h.sheet a.robust).graph.induce B).Connected ∧
      (B ∩ nodes (a.U.wheel (r+q)).rim).Nonempty ∧ (nodes M ∩ B).Nonempty ∧
      ∀ i < q, Disjoint B (nodes (a.U.wheel (r+i)).rim) := by
  obtain ⟨B,sub,conn,last,rim,off⟩ := a.crossing.bridge
  obtain ⟨x,hx,hxd⟩ := last
  have inner : (nodes M ∩ B).Nonempty := rim
  let j : Fin n := ⟨0,by have := (a.U.wheel 0).count; omega⟩
  by_cases eq : r+q = d
  · obtain ⟨s,c⟩ := h.stay_core a.robust conn (off r (by omega)) hx
      (o.behind b.nest hr (by omega) le_rfl hxd)
    exact ⟨B,s,c,⟨x,hx,eq.symm ▸ hxd⟩,inner,fun i hi => off (r+i) (by omega)⟩
  -- Add the last wheel and one column beyond row r+q.
  have lt : r+q < d := by omega
  have ringc : (a.P.induce (nodes (a.U.wheel d).rim)).Connected :=
    (a.U.wheel d).circuit.connected
  have col := a.U.private_conn lt le_rfl j
  have end_rim : a.U.stop (d-1) j ∈ nodes (a.U.wheel d).rim :=
    a.U.stop_rim (by omega) le_rfl j
  have c₁ := induce_union_connected ringc.preconnected col.preconnected
    ⟨_,end_rim,.inl rfl⟩
  have c₂ := induce_union_connected conn.preconnected c₁.preconnected ⟨x,hx,.inl hxd⟩
  have miss : ∀ i < q, Disjoint
      (B ∪ (nodes (a.U.wheel d).rim ∪ a.U.privatePath (r+q) d j))
      (nodes (a.U.wheel (r+i)).rim) := by
    intro i hi
    refine Set.disjoint_union_left.mpr ⟨off (r+i) (by omega),Set.disjoint_union_left.mpr
      ⟨a.U.apart d le_rfl (r+i) (by omega) (by omega),Set.disjoint_left.mpr ?_⟩⟩
    rintro z (rfl|⟨s,rs,sd,t|t⟩) w
    · exact Set.disjoint_left.mp (a.U.apart d le_rfl (r+i) (by omega) (by omega)) end_rim w
    · exact Set.disjoint_left.mp (a.U.apart s (by omega) (r+i) (by omega) (by omega))
        ((a.U.wheel s).sub j t) w
    exact Set.disjoint_left.mp (a.U.clear s sd j (r+i) (by omega)) t w
  obtain ⟨s,c⟩ := h.stay_core a.robust c₂ (by simpa using miss 0 hq) (.inl hx)
    (o.behind b.nest hr (by omega) le_rfl hxd)
  have first := ((a.U.wheel (r+q)).line j).start
  exact ⟨_,s,c,⟨_,.inr (.inr (.inr ⟨r+q,le_rfl,lt,.inl first⟩)),(a.U.wheel (r+q)).sub j first⟩,
    inner.mono (Set.inter_subset_inter_right _ Set.subset_union_left),miss⟩

/-- The channel on rows r to r+q crosses the ring outside row r. -/
theorem outer_crossing (b : a.Cuts D) (o : Oriented a.U r h) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (room : r+q ≤ d) {C : Channel (h.sheet a.robust).graph m q} {f : Fin m → Fin n}
    (mid : ∀ i j, C.mid i j = a.U.mid (r+i) (f j))
    (rims : ∀ i ≤ q, nodes (C.wheel i).rim = nodes (a.U.wheel (r+i)).rim) :
    Crossing C h.core (nodes (a.U.wheel r).rim) (nodes M) := by
  have rimM (i) (hi : i ≤ q) : Disjoint (nodes (a.U.wheel (r+i)).rim) (nodes M) :=
    (Set.disjoint_union_right.mp (a.crossing.later (r+i) (by omega) (by omega))).2
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro x (⟨i,_,iq,t⟩|⟨i,_,iq,j,t⟩)
    · rw [rims i (by omega)] at t
      exact o.behind b.nest hr (by omega) (by omega) t
    rw [mid] at t
    exact o.mid_core b.nest hr (by omega) (by omega) _ t
  · intro i pos iq
    rw [rims i iq]
    exact Set.disjoint_union_right.mpr
      ⟨a.U.apart (r+i) (by omega) r (by omega) (by omega),rimM i iq⟩
  · intro i iq j
    rw [mid]
    exact Set.disjoint_union_right.mpr ⟨a.U.clear (r+i) (by omega) _ r (by omega),
      (Set.disjoint_union_right.mp (a.crossing.radial (r+i) (by omega) _)).2⟩
  · rw [rims 0 (Nat.zero_le _),Nat.add_zero,Set.inter_self]
    exact Disc.inhabited (a.U.wheel r).circuit.connected
  obtain ⟨B,s,c,l,t,off⟩ := a.outer_bridge b o hr hq room
  refine ⟨B,s,c,by rwa [rims q le_rfl],t,fun i hi => ?_⟩
  rw [rims i hi.le]
  exact off i hi

end Active

#print axioms Halo.sheet_use
#print axioms Oriented.sheet_available
#print axioms Halo.stay_core
#print axioms Active.outer_bridge
#print axioms Active.outer_crossing
end GNRS.Tiles
