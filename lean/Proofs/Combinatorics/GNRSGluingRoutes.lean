import Proofs.Combinatorics.GNRSExtractingArms
import Proofs.Combinatorics.GNRSExtractingBase
import Proofs.Combinatorics.GNRSSurgeryShapeStrip

/-!
# Bars of a strip as routes on a later row

Choose some bars of the first strip, with numbers q 0, q 1, …. Lift each
of them to the old cell and continue both ends along the parent's columns
from row c to the gates of a later row e. The results are disjoint routes.
They avoid the deleted set W.

They also miss everything belonging to a child cell which is disjoint
from the chosen bars and columns. The point is that the columns lie in
the core of row c, so they are kept, and a lift adds only dropped vertices.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c e k room κ : ℕ} {rev : Bool} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}

omit [Fintype V] in
/-- The compressed society uses only edges of the compressed cell. -/
theorem pressed_inner {F : SimpleGraph V} {S : Set V} (le : F ≤ E) (sub : K ⊆ T)
    (off : Disjoint K W) : pressed F (T ∩ S) W (K ∩ S) ≤ pressed E T W K := by
  intro x y f
  have hx := f.2.1
  have hy := f.2.2
  obtain ⟨ne,link⟩ := (pressed_iff (Set.inter_subset_inter_left S sub)
    (off.mono_left Set.inter_subset_left) hx hy).mp f
  refine (pressed_iff sub off hx.1 hy.1).mpr ⟨ne,?_⟩
  rcases link with g | ⟨C,hC,b⟩
  · exact .inl (le g)
  obtain ⟨u,hu,r⟩ := b.left
  obtain ⟨v,hv,s⟩ := b.right
  exact .inr ⟨C,fun z m => ⟨⟨(hC m).1.1.1,(hC m).1.2⟩,fun t => (hC m).2 ⟨t,(hC m).1.1.2⟩⟩,
    b.conn.mono (show F.induce C ≤ E.induce C from fun _ _ e => le e),
    ⟨u,hu,le r⟩,⟨v,hv,le s⟩⟩

/-- Columns starting at row c lie in its core. -/
theorem col_core (u : a.Cuts D) (o : Oriented a.U c h) (hc : 1 ≤ c) (ce : c < e) (ed : e ≤ d)
    (i : Fin n) : a.U.privatePath c e i ⊆ h.core := by
  obtain ⟨b,rfl⟩ : ∃ b, c = b+1 := ⟨c-1,by omega⟩
  exact a.arm_core u o ce ed i

namespace Extract
variable (x : Extract a h W K rev k room)

/-- The chord joining the two columns of bar j. -/
def barChord (j : ℕ) (hj : j < x.w) : Chord n := {x.row.x ⟨j,hj⟩,x.row.y ⟨j,hj⟩}

theorem barChord_mem {j : ℕ} (hj : j < x.w) : x.barChord j hj ∈ x.N := x.row.chord ⟨j,hj⟩

theorem barChord_inj {i j : ℕ} (hi : i < x.w) (hj : j < x.w)
    (eq : x.barChord i hi = x.barChord j hj) : i = j := by
  have m : x.row.x ⟨i,hi⟩ ∈ x.barChord j hj := eq ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp m with same | same
  · exact congrArg Fin.val (x.row.first.injective (congrArg (clock x.o) same))
  exact (x.row.distinct _ _ (Finset.mem_singleton.mp same)).elim

theorem bar_kept {j : ℕ} (lo : x.l < j) (hi : j < x.l+k+1) : x.bar j ⊆ K :=
  fun _ m => (x.rung.sub ((x.rung.ladder.thread j lo hi).sub m)).1

/-- A bar meets the core of row c only in the two gates of its columns. -/
theorem bar_core {j : ℕ} (hj : j < x.w) (lo : x.l < j) (hi : j < x.l+k+1) {z : V}
    (m : z ∈ x.bar j) (q : z ∈ h.core) : ∃ i ∈ x.barChord j hj, z = a.U.stop (c-1) i := by
  have t := x.trace j hj lo hi m
  have r := x.routes.route _ (x.barChord_mem hj)
  rcases r.sub t with out | ⟨i,rfl⟩
  · exact (out q).elim
  exact ⟨i,(r.ends i).mp t,rfl⟩

/-- Both gates belong to the bar. -/
theorem bar_gate {j : ℕ} (hj : j < x.w) (lo : x.l < j) (hi : j < x.l+k+1) {i : Fin n}
    (m : i ∈ x.barChord j hj) : a.U.stop (c-1) i ∈ x.bar j := by
  have t := x.rung.ladder.thread j lo hi
  rcases Finset.mem_insert.mp m with rfl | m
  · rw [← x.upper.eq ⟨j,hj⟩]
    exact t.left
  rw [Finset.mem_singleton.mp m,← x.lower.eq ⟨j,hj⟩]
  exact t.right

/-- A bar meets no column but its own two. -/
theorem bar_col (u : a.Cuts D) (o : Oriented a.U c h) (hc : 1 ≤ c) (ce : c < e) (ed : e ≤ d)
    {j : ℕ} (hj : j < x.w) (lo : x.l < j) (hi : j < x.l+k+1) {i : Fin n}
    (off : i ∉ x.barChord j hj) : Disjoint (x.bar j) (a.U.privatePath c e i) := by
  apply Set.disjoint_left.mpr
  intro z m q
  obtain ⟨r,hr,rfl⟩ := x.bar_core hj lo hi m (col_core u o hc ce ed i q)
  have ne : r ≠ i := fun eq => off (eq ▸ hr)
  exact Set.disjoint_left.mp (private_apart a.U (b := c) (c := c) (hc.trans ce.le) ed ne)
    (private_first a.U hc ce ed r) q

/-- No bar reaches the core of a later row. -/
theorem bar_later (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U e l)
    (hc : 1 ≤ c) (ce : c < e) (ed : e ≤ d) {j : ℕ} (hj : j < x.w) (lo : x.l < j)
    (hi : j < x.l+k+1) : Disjoint (x.bar j) l.core := by
  apply Set.disjoint_left.mpr
  intro z m q
  have s := v.strict u.nest o hc ce ed q
  obtain ⟨r,_,rfl⟩ := x.bar_core hj lo hi m s.1
  exact s.2 (a.U.stop_rim hc (ce.le.trans ed) r)

section Choice
variable (q : Fin κ → ℕ) (qw : ∀ j, q j < x.w)

/-- The chords of the chosen bars. -/
def barFamily : Family n := Finset.univ.image fun j => x.barChord (q j) (qw j)

/-- The lifted bar of a chosen chord with the columns at its ends. -/
def barArm (e : ℕ) : Chord n → Set V :=
  extended (a.U.privatePath c e) id
    fun p => ⋃ j, ⋃ (_ : p = x.barChord (q j) (qw j)), x.trim.press.lift (x.bar (q j))

variable {q}

theorem barFamily_sub : x.barFamily q qw ⊆ x.N := by
  intro p hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
  exact x.barChord_mem _

variable (inj : Function.Injective q)
include inj

theorem lift_chord (j : Fin κ) :
    (⋃ i, ⋃ (_ : x.barChord (q j) (qw j) = x.barChord (q i) (qw i)),
      x.trim.press.lift (x.bar (q i))) = x.trim.press.lift (x.bar (q j)) := by
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,eq,m⟩
    rwa [inj (x.barChord_inj _ _ eq)]
  exact fun m => ⟨j,rfl,m⟩

/-- The explicit formula for one arm. -/
theorem barArm_eq (j : Fin κ) : x.barArm q qw e (x.barChord (q j) (qw j)) =
    x.trim.press.lift (x.bar (q j)) ∪ a.U.privatePath c e (x.row.x ⟨q j,qw j⟩) ∪
      a.U.privatePath c e (x.row.y ⟨q j,qw j⟩) := by
  have eq : Finset.univ.filter (id · ∈ x.barChord (q j) (qw j)) = x.barChord (q j) (qw j) := by
    simp
  rw [barArm,extended,eq,x.lift_chord qw inj j,Set.union_assoc]
  congr 1
  simp [barChord]

variable (lo : ∀ j, x.l < q j) (hi : ∀ j, q j < x.l+k+1) (u : a.Cuts D)
  (o : Oriented a.U c h) (hc : 1 ≤ c) (ce : c < e) (ed : e ≤ d)
include lo hi u o hc ce ed

/-- The chosen bars are routes on the gates of row e. -/
theorem barArm_routes (v : Oriented a.U e l) :
    Ear.Routes (internal E T) (a.region l) (a.U.stop (e-1)) (x.barFamily q qw)
      (x.barArm q qw e) := by
  have hm : Matching (x.barFamily q qw) :=
    ⟨fun p m => x.crooked.two p (x.barFamily_sub qw m),
      fun p r m s => x.crooked.unique (x.barFamily_sub qw m) (x.barFamily_sub qw s)⟩
  have one : 1 ≤ e := hc.trans ce.le
  have kept (j) : x.bar (q j) ⊆ K := x.bar_kept (lo j) (hi j)
  have low : l.core ⊆ K := fun _ m => x.core (v.strict u.nest o hc ce ed m).1
  have cols (i) : a.U.privatePath c e i ⊆ K := (col_core u o hc ce ed i).trans x.core
  -- The core of row e meets a lift only where it meets the bar.
  have away (j) : Disjoint (x.trim.press.lift (x.bar (q j))) l.core :=
    x.trim.press.miss (kept j) low (x.bar_later u o v hc ce ed (qw j) (lo j) (hi j))
  have same : relabel id (x.barFamily q qw) = x.barFamily q qw := by
    ext p
    rw [mem_relabel]
    simp
  have each {P : Chord n → Prop} (H : ∀ j, P (x.barChord (q j) (qw j))) :
      ∀ p ∈ x.barFamily q qw, P p := by
    intro p m
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
    exact H j
  rw [← same]
  refine extend Function.injective_id hm (each fun j => ?_) (each fun j => ?_)
    (each fun j => each fun i ne => ?_) (each fun j i m => ?_)
    (fun i => a.arm_region v ed c i) (fun i => a.arm_conn ce ed i)
    (fun i j ne => private_apart a.U one ed ne) (fun i j => private_gate a.U one ed)
    (each fun j i m => ?_) (each fun j i m => ?_)
  · rw [x.lift_chord qw inj j]
    exact fun z m => .inl (Set.disjoint_left.mp (away j) m)
  · rw [x.lift_chord qw inj j]
    have t := (x.rung.ladder.thread (q j) (lo j) (hi j)).conn
    have le : h.rest ≤ E := fun _ _ f => f.1.1.1
    have same := pressed_inner (S := h.society) le x.trim.sub x.trim.off
    exact x.trim.press.conn _ (kept j) (t.mono
      (show (pressed h.rest (T ∩ h.society) W (K ∩ h.society)).induce _ ≤
        (pressed E T W K).induce _ from fun _ _ f => same f))
  · rw [x.lift_chord qw inj j,x.lift_chord qw inj i]
    have ne' : j ≠ i := fun eq => ne (eq ▸ rfl)
    exact x.trim.press.apart _ (kept j) _ (kept i)
      (x.rung.ladder.distinct (lo j) (hi j) (lo i) (hi i) (inj.ne ne'))
  · rw [x.lift_chord qw inj j] at m
    exact Set.disjoint_left.mp (away j) m (a.gate_core l one ed i)
  · rw [x.lift_chord qw inj j]
    exact ⟨_,x.trim.press.keep _ (kept j) (x.bar_gate (qw j) (lo j) (hi j) m),
      private_first a.U hc ce ed i⟩
  rw [x.lift_chord qw inj j]
  exact x.trim.press.miss (kept j) (cols i) (x.bar_col u o hc ce ed (qw j) (lo j) (hi j) m)

/-- No arm uses a deleted vertex. -/
theorem barArm_free {p : Chord n} (hp : p ∈ x.barFamily q qw) :
    Disjoint (x.barArm q qw e p) W := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
  have cols (i) : Disjoint (a.U.privatePath c e i) W :=
    x.trim.off.mono_left ((col_core u o hc ce ed i).trans x.core)
  rw [x.barArm_eq qw inj j]
  exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
    ⟨x.trim.press.free (x.bar_kept (lo j) (hi j)),cols _⟩,cols _⟩

/-- The arms avoid every child cell which misses the bars and columns.
The child may start at any row s from c on. -/
theorem barArm_aside {T' : Set V} {n' s : ℕ} {f : Fin n' → Fin n} (hs : c ≤ s) (sub : T' ⊆ K)
    (bars : ∀ j, Disjoint T' (x.bar (q j)))
    (cols : ∀ j, ∀ i ∈ x.barChord (q j) (qw j), Disjoint T' (a.U.privatePath c e i))
    (ne : ∀ i j, f i ∉ x.barChord (q j) (qw j)) :
    Aside a x.trim.press T' f s e (x.barFamily q qw) (x.barArm q qw e) := by
  have kept (i) : a.U.privatePath c e i ⊆ K := (col_core u o hc ce ed i).trans x.core
  constructor
  · intro p hp A hA
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    have side {i} (m : i ∈ x.barChord (q j) (qw j)) :
        Disjoint (a.U.privatePath c e i) (x.trim.press.lift A) :=
      (x.trim.press.miss (hA.trans sub) (kept i) ((cols j i m).mono_left hA)).symm
    rw [x.barArm_eq qw inj j]
    exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨x.trim.press.apart _ (x.bar_kept (lo j) (hi j)) _ (hA.trans sub)
        ((bars j).symm.mono_right hA),
        side (Finset.mem_insert_self _ _)⟩,
      side (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  intro p hp i
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
  have less := private_mono a.U (e := e) (show c ≤ s+1 by omega) (f i)
  have side {r} (m : r ∈ x.barChord (q j) (qw j)) :
      Disjoint (a.U.privatePath c e r) (a.U.privatePath (s+1) e (f i)) :=
    private_apart a.U (hc.trans ce.le) ed fun eq => ne i j (eq ▸ m)
  rw [x.barArm_eq qw inj j]
  exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
    ⟨x.trim.press.miss (x.bar_kept (lo j) (hi j)) (less.trans (kept _))
      ((x.bar_col u o hc ce ed (qw j) (lo j) (hi j) (ne i j)).mono_right less),
      side (Finset.mem_insert_self _ _)⟩,
    side (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

end Choice
end Extract

#print axioms pressed_inner
#print axioms col_core
#print axioms Extract.barChord_mem
#print axioms Extract.barChord_inj
#print axioms Extract.bar_kept
#print axioms Extract.bar_core
#print axioms Extract.bar_gate
#print axioms Extract.bar_col
#print axioms Extract.bar_later
#print axioms Extract.barFamily_sub
#print axioms Extract.lift_chord
#print axioms Extract.barArm_eq
#print axioms Extract.barArm_routes
#print axioms Extract.barArm_free
#print axioms Extract.barArm_aside

end GNRS.Tiles
