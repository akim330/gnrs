import Proofs.Combinatorics.GNRSClosingExitNear

/-!
# From the parent's gates to the exits

Each arm of a cut is lifted to the old graph and continued along a
column of the parent to its gate on row e. Follow it from that gate
until just before the connecting set J of the two near sides. The last
vertex is the exit. It may be a dropped vertex. The gate itself is never
an exit, because the search starts one step after it.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u

section Sets
variable {V : Type u} {G : SimpleGraph V} {S J : Set V} {x : V}

/-- Walk in a connected set until just before J. -/
theorem approach (c : (G.induce S).Connected) (hx : x ∈ S \ J) (hit : (S ∩ J).Nonempty) :
    ∃ P ⊆ S \ J, (G.induce P).Connected ∧ x ∈ P ∧ ∃ p ∈ P, ∃ y ∈ J, G.Adj p y := by
  obtain ⟨p,hp,y,hy,e⟩ := part_exit c hx hit
  exact ⟨_,part_sub G _ _,part_connected G hx,mem_part G hx,p,hp,y,hy.2,e⟩

/-- Disjoint connected sets with ends in two given sets form a linkage. -/
theorem linkage_sets {k : ℕ} {Q Y Y' : Set V} (B : Fin k → Set V) (sub : ∀ i, B i ⊆ Q)
    (conn : ∀ i, (G.induce (B i)).Connected) (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (s t : Fin k → V) (hs : ∀ i, s i ∈ B i ∧ s i ∈ Y) (ht : ∀ i, t i ∈ B i ∧ t i ∈ Y') :
    Grid.Linkage (G.induce Q) (Subtype.val ⁻¹' Y) (Subtype.val ⁻¹' Y') k := by
  have path (i : Fin k) : ∃ p : (G.induce Q).Walk ⟨s i,sub i (hs i).1⟩ ⟨t i,sub i (ht i).1⟩,
      p.IsPath ∧ ∀ v ∈ p.support, (v : V) ∈ B i := by
    obtain ⟨p,hp⟩ := (conn i).exists_isPath ⟨s i,(hs i).1⟩ ⟨t i,(ht i).1⟩
    let e : G.induce (B i) →g G.induce Q := ⟨fun v => ⟨v,sub i v.property⟩,fun h => h⟩
    have inj : Function.Injective e := fun u v h =>
      Subtype.ext (congrArg (fun v : Q => (v : V)) h)
    refine ⟨p.map e,hp.map inj,fun v hv => ?_⟩
    rw [Walk.support_map] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.property
  choose p hp using path
  refine ⟨_,_,p,fun i => ⟨(hs i).2,(ht i).2,(hp i).1⟩,fun i j ne v hv hv' => ?_⟩
  exact Set.disjoint_left.mp (dis i j ne) ((hp i).2 v hv) ((hp j).2 v hv')

end Sets

variable {V : Type u} [Fintype V]
variable {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V} {i : Fin q}
  {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ n₁ d₁ : ℕ}
  {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ}

namespace Rooms
variable (v : Rooms tw X n₂ d₂)

/-- The part of the old graph used by cell j: its lift and its columns. -/
def land (j : Fin 2) : Set V :=
  tw.trim.press.lift (v.C j) ∪
    ⋃ x, a.U.privatePath (v.base j+1) e (tw.col j (v.pick j x))

theorem cell_kept (j : Fin 2) : v.C j ⊆ K := fun _ m => tw.society_kept (v.sub j m).1

/-- A gate of row e is not in the common society. -/
theorem gate_far (he : 1 ≤ e) (ed : e ≤ d) (x : Fin n) : a.U.stop (e-1) x ∉ tw.T₂ :=
  fun m => (tw.place 0).under (.inl m) (a.gate_core g he ed x)

theorem gate_lift (he : 1 ≤ e) (ed : e ≤ d) (x : Fin n) {B : Set V} (hB : B ⊆ tw.T₂) :
    a.U.stop (e-1) x ∉ tw.trim.press.lift B := fun m =>
  gate_far he ed x (hB ((tw.trim.press.kept (hB.trans tw.society_kept)).subset
    ⟨m,(tw.place 0).gates ⟨x,rfl⟩⟩))

theorem land_region (o : Oriented a.U e g) (ed : e ≤ d) (j : Fin 2) :
    v.land j ⊆ a.region g := by
  rintro x (m | m)
  · rcases tw.trim.press.extra _ (v.cell_kept j) m with b | b
    · exact .inl ((tw.place 0).under (.inl (v.sub j b).1))
    exact .inl ((tw.place 0).under (.inr b.1))
  obtain ⟨y,m⟩ := Set.mem_iUnion.mp m
  exact a.arm_region o ed _ _ m

theorem land_gate (he : 1 ≤ e) (ed : e ≤ d) (j : Fin 2) {x : Fin n}
    (m : a.U.stop (e-1) x ∈ v.land j) : x ∈ Set.range (tw.col j ∘ v.pick j) := by
  rcases m with m | m
  · exact (gate_lift he ed x (fun _ b => (v.sub j b).1) m).elim
  obtain ⟨y,m⟩ := Set.mem_iUnion.mp m
  exact ⟨y,((private_gate a.U he ed).mp m).symm⟩

/-- The two sides use disjoint parts of the old graph. -/
theorem land_apart (ed : e ≤ d) (pos : ∀ j, 1 < v.deep j) : Disjoint (v.land 0) (v.land 1) := by
  have room := (v.place 0).room
  have ne (x : Fin (v.cols 0)) (y : Fin (v.cols 1)) :
      tw.col 0 (v.pick 0 x) ≠ tw.col 1 (v.pick 1 y) := by
    intro eq
    have l := tw.lead (v.pick 0 x) ⟨0,tw.pos⟩
    have r := tw.mid (v.pick 1 y) ⟨0,tw.pos⟩
    rw [eq] at l
    exact lt_asymm l r
  refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,?_⟩,
    Set.disjoint_union_right.mpr ⟨?_,?_⟩⟩
  · exact tw.trim.press.apart _ (v.cell_kept 0) _ (v.cell_kept 1) v.apart
  · refine Set.disjoint_iUnion_right.mpr fun y => ?_
    exact tw.trim.press.miss (v.cell_kept 0) ((v.place 1).columns y)
      (v.column_miss ed (pos 1) (by decide) y).symm
  · refine Set.disjoint_iUnion_left.mpr fun x => ?_
    exact (tw.trim.press.miss (v.cell_kept 1) ((v.place 0).columns x)
      (v.column_miss ed (pos 0) (by decide) x).symm).symm
  refine Set.disjoint_iUnion_left.mpr fun x => Set.disjoint_iUnion_right.mpr fun y => ?_
  exact private_apart a.U (by omega) ed (ne x y)

/-- The chords of the strip miss both sides. -/
theorem land_rungs (j : Fin 2) {p : Chord n} (hp : p ∈ tw.rungs) :
    Disjoint (tw.arm p) (v.land j) := by
  refine Set.disjoint_union_right.mpr ⟨(tw.aside j).cell p hp _ fun _ b => (v.sub j b).1,
    Set.disjoint_iUnion_right.mpr fun x => ?_⟩
  exact ((tw.aside j).arms p hp (v.pick j x)).mono_right
    (private_mono a.U (Nat.succ_le_succ (v.later j)) _)

end Rooms

namespace Fans
variable {v : Rooms tw X n₂ d₂} {r k : ℕ} (F : Fans v r k)

/-- The columns from row r on miss both near sides and z. -/
theorem column_near (ed : e ≤ d) (hr : 1 ≤ r) (room : ∀ j, r < v.deep j) (j : Fin 2)
    (x : Fin (v.cols j)) : Disjoint (a.U.privatePath (v.base j+r) e (tw.col j (v.pick j x)))
      (insert F.z (F.N 0 ∪ F.N 1)) := by
  have pos : 1 < v.deep j := hr.trans_lt (room j)
  have mono := private_mono a.U (show v.base j+1 ≤ v.base j+r by omega)
    (e := e) (tw.col j (v.pick j x))
  have side (l : Fin 2) : Disjoint
      (a.U.privatePath (v.base j+r) e (tw.col j (v.pick j x))) (F.N l) := by
    by_cases eq : j = l
    · subst eq
      exact ((v.place j).tail r hr (room j) _ _ (F.cut.side j) x).mono_right (F.ex j).inside
    exact (v.column_miss ed pos eq x).mono mono (F.near_cell l)
  refine Set.disjoint_insert_right.mpr ⟨fun m => ?_,
    Set.disjoint_union_right.mpr ⟨side 0,side 1⟩⟩
  have hz : F.z ∈ Z ∪ W ∪ X := F.mem.elim (fun w => .inl (.inr w)) .inr
  exact Set.disjoint_left.mp (v.column_live ed pos x) (mono m) hz

variable {J : Set V}
  (far : ∀ B ⊆ K, Disjoint B (insert F.z (F.N 0 ∪ F.N 1)) → Disjoint J (tw.trim.press.lift B))
  (into : ∀ j, F.N j ⊆ J)

include far in
theorem column_far (ed : e ≤ d) (hr : 1 ≤ r) (room : ∀ j, r < v.deep j) (j : Fin 2)
    (x : Fin (v.cols j)) :
    Disjoint J (a.U.privatePath (v.base j+r) e (tw.col j (v.pick j x))) := by
  have kept : a.U.privatePath (v.base j+r) e (tw.col j (v.pick j x)) ⊆ K :=
    (private_mono a.U (by omega) _).trans ((v.place j).columns x)
  exact (far _ kept (F.column_near ed hr room j x)).mono_right (tw.trim.press.keep _ kept)

include far into in
/-- One arm, from its gate on row e to its exit just before J. -/
theorem branch (ed : e ≤ d) (hr : 1 ≤ r) (room : ∀ j, r < v.deep j) (j : Fin 2) (t : Fin k) :
    ∃ (x : Fin (v.cols j)) (P : Set V) (p : V), (v.act j).U.stop (r-1) x ∈ F.arm j t ∧
      P ⊆ tw.trim.press.lift (F.arm j t) ∪
        a.U.privatePath (v.base j+r) e (tw.col j (v.pick j x)) ∧
      Disjoint J P ∧ ((internal E T).induce P).Connected ∧
      a.U.stop (e-1) (tw.col j (v.pick j x)) ∈ P ∧ p ∈ P ∧
      p ∉ Set.range (a.U.stop (e-1)) ∧ ∃ y ∈ J, (internal E T).Adj p y := by
  obtain ⟨sub,conn,meet,x,hx⟩ := (F.ex j).arms t
  have wide := (v.place j).room
  have less := room j
  have soc : F.arm j t ⊆ tw.T₂ := fun _ m => (v.sub j (sub m).1).1
  have kept := soc.trans tw.society_kept
  let s := tw.col j (v.pick j x)
  have cols : a.U.column (v.base j+r) e s ⊆ a.U.privatePath (v.base j+r) e s := fun _ => .inr
  have away := F.column_far far ed hr room j x
  have lifted := tw.trim.press.conn _ kept (conn.mono fun _ _ h => (v.place j).edges h)
  have column : ((internal E T).induce (a.U.column (v.base j+r) e s)).Connected :=
    (a.U.column_conn (by omega) ed s).mono fun _ _ h => a.real h
  -- The arm and the column share the gate of the cell.
  have share : a.U.stop (v.base j+r-1) s ∈ a.U.column (v.base j+r) e s :=
    ⟨_,le_rfl,by omega,.inl (a.U.stop_block (by omega) (by omega) s)⟩
  have own : a.U.stop (v.base j+r-1) s ∈ F.arm j t := by
    have eq := (v.place j).gate hr less x
    rw [eq] at hx
    exact hx
  have whole := induce_union_connected lifted.preconnected column.preconnected
    ⟨_,tw.trim.press.keep _ kept own,share⟩
  obtain ⟨x₀,h₀,e₀⟩ := a.U.enter (show v.base j+r < e by omega) ed s
  have start : F.w j t ∈ F.arm j t ∩ F.N j := meet.superset rfl
  obtain ⟨P,hP,cP,mP,p,pP,y,hy,ad⟩ := approach whole
    ⟨.inr h₀,fun b => Set.disjoint_left.mp away b (cols h₀)⟩
    ⟨F.w j t,.inl (tw.trim.press.keep _ kept start.1),into j start.2⟩
  refine ⟨x,insert (a.U.stop (e-1) s) P,p,hx,?_,?_,insert_connected cP mP (a.real e₀),
    .inl rfl,.inr pP,?_,y,hy,ad⟩
  · refine Set.insert_subset (.inr (.inl rfl)) fun b m => ?_
    exact (hP m).1.imp id fun b => cols b
  · exact Set.disjoint_insert_right.mpr
      ⟨fun b => Set.disjoint_left.mp away b (.inl rfl),
        Set.disjoint_right.mpr fun _ m => (hP m).2⟩
  rintro ⟨b,rfl⟩
  rcases (hP pP).1 with m | m
  · exact Rooms.gate_lift (by omega) ed b soc m
  exact Set.disjoint_left.mp (a.U.column_rim ed s) m (a.U.stop_rim (by omega) ed b)

end Fans

#print axioms approach
#print axioms linkage_sets
#print axioms Rooms.land_apart
#print axioms Rooms.land_rungs
#print axioms Fans.column_far
#print axioms Fans.branch
end GNRS.Tiles
