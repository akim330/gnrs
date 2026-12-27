import Proofs.Combinatorics.GNRSOpeningGlue
import Proofs.Combinatorics.GNRSOpeningReachColumn
import Proofs.Combinatorics.GNRSGluingInside

/-!
# Position of the two rings in the parent

Both rings use rows c, …, c+δ of the parent and whole columns of it. The
rest of such a column up to row b, with its block on row b, is connected
in the ring and misses its first rows. After row b the column has left
the common society. So both rings are children of the parent.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b e k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}
  {l' : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}

/-- The part of a parent's column from row q on, up to its whole block on
row b, lies beyond row q. -/
theorem Active.full_core {q : ℕ}
    {f : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel q).rim} (w : Oriented a.U q f)
    (hq : 1 ≤ q) (qb : q < b) (bd : b ≤ d) (p : Fin n) : a.U.fullColumn q b p ⊆ f.core := by
  rintro v (m | m)
  · exact a.private_core w hq le_rfl qb bd p (.inr m)
  exact w.behind (a.nested D) hq qb.le bd ((a.U.wheel b).sub p m)

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

theorem out_clean (fr : x.Framed) : Disjoint y.outSet (Z ∪ W) := by
  have sub : y.outSet ⊆ K := Set.union_subset
    ((sector_core _ y.sectors.roll.roll.roll.split).trans x.core)
    (F.left_sub.trans (x.rung.sub.trans Set.inter_subset_left))
  refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_left.mpr ⟨?_,?_⟩,
    x.trim.off.mono_left sub⟩
  · exact h.flat.clean.mono_left fun _ m =>
      (sector_core _ y.sectors.roll.roll.roll.split m).1
  exact (x.strip_live fr).mono_left F.left_sub

theorem in_clean (fr : x.Framed) : Disjoint y.inSet (Z ∪ W) := by
  have sub : y.inSet ⊆ K := Set.union_subset
    ((sector_core _ y.sectors.roll.split).trans x.core)
    (F.right_sub.trans (x.rung.sub.trans Set.inter_subset_left))
  refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_left.mpr ⟨?_,?_⟩,
    x.trim.off.mono_left sub⟩
  · exact h.flat.clean.mono_left fun _ m => (sector_core _ y.sectors.roll.split m).1
  exact (x.strip_live fr).mono_left F.right_sub

section Place
variable (fr : x.Framed) (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g)
  (w : Oriented a.U e l') (hc : 2 ≤ c) (cb : c+δ < b) (be : b < e) (ed : e ≤ d) (pos : 0 < δ)
  (hk : 2 ≤ k) (ro : Ring y.outGraph y.outSet (nearOut x) y.bareOut)
  (ri : Ring y.inGraph y.inSet (nearIn x) y.bareIn)
include fr u o v w hc cb be ed pos hk ro ri

omit fr hk pos w in
/-- What the common society keeps of a column from row r on. -/
theorem column_end (r : ℕ) (p : Fin n) :
    y.cell ∩ a.U.privatePath r e p ⊆ a.U.fullColumn r b p := by
  rintro v₁ ⟨m,t⟩
  have far (q : v₁ ∈ a.U.privatePath b e p) : v₁ ∈ (a.U.wheel b).rim :=
    (y.core_cell ro ri u o v (by omega) (by omega) (by omega)
      ⟨a.private_core v (by omega) le_rfl be ed p q,m⟩).2
  have last : v₁ ≠ a.U.stop (e-1) p := by
    rintro rfl
    exact Set.disjoint_left.mp (a.U.apart b (by omega) e ed be.ne) (far (.inl rfl))
      (a.U.stop_rim (by omega) ed p)
  rcases t with t | ⟨i,lo,hi,t⟩
  · exact (last t).elim
  by_cases early : i < b
  · exact .inl ⟨i,lo,early,t⟩
  have q : v₁ ∈ a.U.column b e p := ⟨i,by omega,hi,t⟩
  exact .inr (column_block a.U be ed q (far (.inr q)))

/-- The common argument for both rings. -/
theorem child {width : ℕ} {N : List V} (a' : Active y.graph y.cell (Z ∪ W) N width δ)
    {f : Fin width → Fin n} (order : ∃ w, StrictMono (clock w ∘ f))
    (start : a'.U.start = fun i j => a.U.start (c+i) (f j))
    (stop : a'.U.stop = fun i j => a.U.stop (c+i) (f j))
    (mid : a'.U.mid = fun i j => a.U.mid (c+i) (f j))
    (blocks : ∀ i ≤ δ, ∀ j, (a.U.wheel (c+i)).block (f j) <+: (a'.U.wheel i).block j)
    {q : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel (c+δ)).rim}
    (ow : Oriented a.U (c+δ) q) (off : ∀ i < δ, Disjoint (nodes (a'.U.wheel i).rim) q.core)
    (conn : ∀ j, (a'.P.induce (a.U.fullColumn (c+δ) b (f j))).Connected) :
    Inside a a' f c e (pressed E T W K) K l' ∧
      ∀ i < δ, ∀ j, nodes ((a.U.wheel (c+i)).block (f j)) ⊆ nodes (a'.U.wheel i).rim := by
  have bl : ∀ i < δ, ∀ j,
      nodes ((a.U.wheel (c+i)).block (f j)) ⊆ nodes (a'.U.wheel i).rim :=
    fun i hi j _ t => (a'.U.wheel i).sub j ((blocks i hi.le j).subset t)
  have deep : l'.core ⊆ K := fun _ t => x.core (w.strict u.nest o (by omega) (by omega) ed t).1
  refine ⟨⟨by omega,y.cell_sub ro ri,
    fun _ _ t => y.graph_le fr (by omega) (by omega) (by omega) hk t.1,order,
    fun i _ j => by rw [start],fun i _ j => by rw [stop],fun i _ j => by rw [mid],?_,?_,
    fun j => (a.private_core o (by omega) (b := c+1) (by omega) (by omega) ed (f j)).trans x.core,
    fun r hr rδ _ _ v' => a'.tail_core (fun i _ j => by rw [mid]) bl (fun j =>
      ⟨_,conn j,y.column_end u o v hc cb be ed ro ri _ (f j),?_,fun i _ hi => ?_⟩) hr rδ v'⟩,bl⟩
  · rintro r (m | m) t
    swap
    · exact m.2 (deep t)
    have s := w.strict u.nest v (by omega) be ed t
    exact s.2 (y.core_cell ro ri u o v (by omega) (by omega) (by omega) ⟨s.1,m⟩).2
  · rintro _ ⟨j,rfl⟩
    exact deep (l'.rim (a.U.stop_rim (by omega) ed j))
  · rw [stop]
    have e : c+(δ-1) = c+δ-1 := by omega
    change a.U.stop (c+(δ-1)) (f j) ∈ _
    rw [e]
    exact .inl ⟨c+δ,le_rfl,cb,.inl (a.U.stop_block (by omega) (by omega) (f j))⟩
  exact ((off i hi).mono_right (a.full_core ow (by omega) cb (by omega) (f j))).symm

omit fr w hk pos ro ri in
theorem in_conn {l width : ℕ}
    (lo : offset x.o (x.row.x (s.slot (x.l+k+1))) < l)
    (hi : l+width ≤ offset x.o (x.row.y (s.slot (x.l+k+1)))) (j : Fin width) :
    (y.inGraph.induce (a.U.fullColumn (c+δ) b (pick x.o l j))).Connected := by
  have lm := s.lm
  have mz := s.middle
  have fit := v.band_zone u.nest o a.robust (by omega : 1 ≤ c) (by omega : c < b) (by omega)
  have f := (s.decreasing a.U (by omega : 1 ≤ c) (by omega : c+δ ≤ d) x.row x.down).first
  have pi : offset x.o (pick x.o l j) = l+j.val :=
    pick_offset (hi.trans (offset_lt _ _).le) j
  have one := f.ig.trans (f.gx.trans_le ((f.fan.incl (Nat.zero_le _) le_rfl).1))
  have two := ((f.fan.incl (Nat.zero_le _) le_rfl).2.trans_lt f.yt).trans f.tj
  have := f.xh
  have := f.ky
  exact ((full_keep y.into y.sectors.roll.split fit (by omega) (by omega) (by omega) y.p₂ y.p₃
    (o := x.o) (by change _ at one ⊢; rw [pi]; exact (one.trans f.xh).trans (by exact lo.trans_le (by omega)))
    (by rw [pi]; exact lt_of_lt_of_le (by omega) (hi.trans (f.ky.trans two).le))).2 (c+δ)
      (by omega) cb).mono fun _ _ e => .inl e

omit fr w hk pos ro ri in
theorem out_conn {l width : ℕ}
    (lo : offset (x.row.y (s.slot (m+1))) (x.row.y (s.slot x.l)) < l)
    (hi : l+width ≤ offset (x.row.y (s.slot (m+1))) (x.row.x (s.slot x.l))) (j : Fin width) :
    (y.outGraph.induce
      (a.U.fullColumn (c+δ) b (pick (x.row.y (s.slot (m+1))) l j))).Connected := by
  have lm := s.lm
  have mz := s.middle
  have fit := v.band_zone u.nest o a.robust (by omega : 1 ≤ c) (by omega : c < b) (by omega)
  have f := (s.decreasing a.U (by omega : 1 ≤ c) (by omega : c+δ ≤ d) x.row x.down).second
  have pi : offset (x.row.y (s.slot (m+1))) (pick (x.row.y (s.slot (m+1))) l j) = l+j.val :=
    pick_offset (hi.trans (offset_lt _ _).le) j
  have one := f.ig.trans (f.gx.trans_le ((f.fan.incl (Nat.zero_le _) le_rfl).1))
  have two := ((f.fan.incl (Nat.zero_le _) le_rfl).2.trans_lt f.yt).trans f.tj
  exact ((full_keep y.out y.sectors.roll.roll.roll.split fit (by omega) (by omega) (by omega)
    y.p₄ y.p₁ (o := x.row.y (s.slot (m+1)))
    (by rw [pi]; exact (one.trans f.xh).trans (by exact lo.trans_le (by omega)))
    (by rw [pi]; exact lt_of_lt_of_le (by omega) (hi.trans (f.ky.trans two).le))).2 (c+δ)
      (by omega) cb).mono fun _ _ e => .inl e

end Place
end Crest

#print axioms Crest.child
#print axioms Crest.in_conn
#print axioms Crest.out_conn
end GNRS.Tiles
