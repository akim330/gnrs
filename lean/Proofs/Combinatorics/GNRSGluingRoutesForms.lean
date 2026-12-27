import Proofs.Combinatorics.GNRSGluingRoutes

/-!
# Two forms of the routes along bars

`Extract.arms` takes κ consecutive bars of a strip of either type. It also
returns the row formed by these bars. `Extract.arms_select` takes any
increasing choice of bars in a planar strip and allows a child cell which
starts at a later row.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c e k room m κ : ℕ} {rev : Bool} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}

/-- The bars m, …, m+κ-1 of a strip, lifted and prolonged by the parent's
columns, are routes on the gates of row e. They are Aside of every child
cell which misses them. -/
theorem Extract.arms (x : Extract a h W K rev k room) (u : a.Cuts D)
    (o : Oriented a.U c h) (v : Oriented a.U e l) (_ok : Narrow G E T Z)
    (hc : 1 ≤ c) (ce : c < e) (ed : e < d) (lo : x.l < m) (hi : m+κ ≤ x.l+k+1) :
    ∃ (N : Family n) (B : Chord n → Set V) (R : Bend.Row N x.o κ), N ⊆ x.N ∧ Matching N ∧
      Channel.Sorted x.o R.y rev ∧
      (∀ (j : Fin κ) (hj : m+j < x.w),
        R.x j = x.row.x ⟨m+j,hj⟩ ∧ R.y j = x.row.y ⟨m+j,hj⟩ ∧
        B {R.x j,R.y j} = x.trim.press.lift (x.bar (m+j)) ∪
          a.U.privatePath c e (R.x j) ∪ a.U.privatePath c e (R.y j)) ∧
      (∀ p ∈ N, ∃ j, p = {R.x j,R.y j}) ∧
      Ear.Routes (internal E T) (a.region l) (a.U.stop (e-1)) N B ∧
      ∀ (T' : Set V) (n' : ℕ) (f : Fin n' → Fin n), T' ⊆ K →
        (∀ j : Fin κ, Disjoint T' (x.bar (m+j) ∪ a.U.privatePath c e (R.x j) ∪
          a.U.privatePath c e (R.y j))) →
        (∀ i j, f i ≠ R.x j ∧ f i ≠ R.y j) → Aside a x.trim.press T' f c e N B := by
  let q : Fin κ → ℕ := fun j => m+j
  have last := x.last
  have qw (j) : q j < x.w := by dsimp only [q]; omega
  have ql (j) : x.l < q j := by dsimp only [q]; omega
  have qr (j) : q j < x.l+k+1 := by dsimp only [q]; omega
  have inj : Function.Injective q := fun i j eq => Fin.ext (Nat.add_left_cancel eq)
  have inc : StrictMono fun j => (⟨q j,qw j⟩ : Fin x.w) :=
    fun i j lt => Fin.mk_lt_mk.mpr (Nat.add_lt_add_left lt m)
  have sub := x.barFamily_sub qw
  let R : Bend.Row (x.barFamily q qw) x.o κ :=
    { x.row.select _ inc with
      chord := fun j => Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩ }
  refine ⟨x.barFamily q qw,x.barArm q qw e,R,sub,
    ⟨fun p t => x.crooked.two p (sub t),fun p r t s => x.crooked.unique (sub t) (sub s)⟩,
    ?_,fun j _ => ⟨rfl,rfl,x.barArm_eq qw inj j⟩,fun p t => ?_,
    x.barArm_routes qw inj ql qr u o hc ce ed.le v,fun T' n' f keep miss ne => ?_⟩
  · have s := x.sorted
    cases rev
    · exact (show StrictMono (clock x.o ∘ x.row.y) from s).comp inc
    exact (show StrictAnti (clock x.o ∘ x.row.y) from s).comp_strictMono inc
  · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp t
    exact ⟨j,eq.symm⟩
  refine x.barArm_aside qw inj ql qr u o hc ce ed.le le_rfl keep
    (fun j => (miss j).mono_right (Set.subset_union_left.trans Set.subset_union_left))
    (fun j i t => ?_) fun i j t => ?_
  · rcases Finset.mem_insert.mp t with rfl | t
    · exact (miss j).mono_right (Set.subset_union_right.trans Set.subset_union_left)
    rw [Finset.mem_singleton.mp t]
    exact (miss j).mono_right Set.subset_union_right
  exact (Finset.mem_insert.mp t).elim (ne i j).1 fun t => (ne i j).2 (Finset.mem_singleton.mp t)

/-- Any increasing choice of bars in a planar strip. The arms avoid the
deleted vertices, and the child may start at a row s after row c. -/
theorem Extract.arms_select (x : Extract a h W K true k room) (u : a.Cuts D)
    (o : Oriented a.U c h) (w : Oriented a.U e l) (hc : 2 ≤ c) (ce : c+1 < e) (ed : e < d)
    {ℓ : ℕ} (q : Fin ℓ → ℕ) (qw : ∀ j, q j < x.w) (lo : ∀ j, x.l < q j)
    (hi : ∀ j, q j < x.l+k+1) (inc : StrictMono q) {T₂ : Set V} (sub : T₂ ⊆ K) {n' s : ℕ}
    (hs : c ≤ s) (bars : ∀ j, Disjoint T₂ (x.bar (q j)))
    (cols : ∀ j, Disjoint T₂ (a.U.privatePath c e (x.row.x ⟨q j,qw j⟩) ∪
      a.U.privatePath c e (x.row.y ⟨q j,qw j⟩)))
    (f : Fin n' → Fin n)
    (ne : ∀ i j, f i ≠ x.row.x ⟨q j,qw j⟩ ∧ f i ≠ x.row.y ⟨q j,qw j⟩) :
    let N : Family n := Finset.univ.image fun j => {x.row.x ⟨q j,qw j⟩,x.row.y ⟨q j,qw j⟩}
    ∃ arm : Chord n → Set V,
      Ear.Routes (internal E T) (a.region l) (a.U.stop (e-1)) N arm ∧
      (∀ p ∈ N, Disjoint (arm p) W) ∧ Aside a x.trim.press T₂ f s e N arm := by
  have one : 1 ≤ c := by omega
  have less : c < e := by omega
  refine ⟨x.barArm q qw e,x.barArm_routes qw inc.injective lo hi u o one less ed.le w,
    fun p t => x.barArm_free qw inc.injective lo hi u o one less ed.le t,
    x.barArm_aside qw inc.injective lo hi u o one less ed.le hs sub bars (fun j i t => ?_)
      fun i j t => ?_⟩
  · rcases Finset.mem_insert.mp t with rfl | t
    · exact (cols j).mono_right Set.subset_union_left
    rw [Finset.mem_singleton.mp t]
    exact (cols j).mono_right Set.subset_union_right
  exact (Finset.mem_insert.mp t).elim (ne i j).1 fun t => (ne i j).2 (Finset.mem_singleton.mp t)

#print axioms Extract.arms
#print axioms Extract.arms_select

end GNRS.Tiles
