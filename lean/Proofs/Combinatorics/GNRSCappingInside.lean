import Proofs.Combinatorics.GNRSCappingCell

/-!
# The new channel lies inside the parent

The new ring uses rows c, c+1, … of the parent and a block of
consecutive columns between the two ends of the strip. Beyond its last
row these columns stay in the first gap up to row b. They do not meet
the new wheels, and after row b they leave the ring.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel
open Flat.Channel.Fan Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b e k room m z δ width l₀ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}
  {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}

theorem pick_mono {n k : ℕ} {o : Fin n} (fit : l₀+k ≤ n) :
    StrictMono (clock o ∘ pick (k := k) o l₀) := fun i j ij => by
  refine (Splitting.offset_iff o _ _).mp ?_
  rw [pick_offset fit,pick_offset fit]
  exact Nat.add_lt_add_left ij l₀

namespace Crown
variable {x : Extract a h W K false k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crown x g s F)

/-- The columns of the new channel lie over the first gap. -/
theorem gap_column (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) {p : Fin n}
    (lo : offset x.o (x.row.x (s.slot (z-1))) < offset x.o p)
    (hi : offset x.o p < offset x.o (x.row.y (s.slot (m+1)))) :
    a.U.fullColumn c b p ⊆ y.gap.sheet.face ∧ ∀ q, c ≤ q → q < b →
      (y.ringGraph.induce (a.U.fullColumn q b p)).Connected := by
  have fit := v.band_zone u.nest o a.robust hc cb bd
  obtain ⟨sub,conn⟩ := full_keep y.gap y.sectors.roll.split fit hc cb bd y.p₂ y.p₃ lo hi
  exact ⟨sub,fun q cq qb => (conn q cq qb).mono fun _ _ e => .inl (.inl (.inl e))⟩

theorem inside {N : SimpleGraph V} {C : Channel y.ringGraph width δ}
    (ring : Ring y.ringGraph y.ringSet x.near y.far) (two : Biconnected y.ringGraph y.ringSet)
    (cross : Crossing C y.ringSet (nodes x.near) (nodes y.far))
    (eq : y.left ∩ y.ringSet = nodes x.near) (clean : Disjoint y.ringSet (Z ∪ W))
    (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (w : Oriented a.U e l)
    (hc : 1 ≤ c) (pos : 0 < δ) (cb : c+δ < b) (be : b < e) (ed : e < d) (hk : 2 ≤ k)
    (edges : internal (internal N y.left ⊔ y.ringGraph) (y.left ∪ y.ringSet) ≤
      pressed E T W K) (sub : y.ringSet ⊆ K)
    (lo : offset x.o (x.row.x (s.slot (x.l+k+1))) < l₀)
    (hi : l₀+width ≤ offset x.o (x.row.y (s.slot x.l)))
    (start : C.start = fun i j => a.U.start (c+i) (pick x.o l₀ j))
    (stop : C.stop = fun i j => a.U.stop (c+i) (pick x.o l₀ j))
    (mid : C.mid = fun i j => a.U.mid (c+i) (pick x.o l₀ j))
    (blocks : ∀ i ≤ δ, ∀ j, (a.U.wheel (c+i)).block (pick x.o l₀ j) <+: (C.wheel i).block j)
    (rims : ∀ i ≤ δ, ∃ p q L, a.U.Arch x.o c i p q L ∧
      nodes (C.wheel i).rim ⊆ nodes L ∪ F.A ∪ y.gap'.sheet.face ∪ F.C) :
    Inside a (Active.install N ring two cross eq clean) (pick x.o l₀) c e
      (pressed E T W K) K l := by
  have lm := s.lm
  have zr := s.zr
  have mz := s.middle
  have last := offset_lt x.o (x.row.y (s.slot x.l))
  have fit : l₀+width ≤ n := by omega
  have value {i} (h : i ≤ x.l+k+1) : (s.slot i).val = i := s.value h
  have lt {i j} (hj : j ≤ x.l+k+1) (h : i < j) : s.slot i < s.slot j := by
    rw [Fin.lt_def,value (by omega),value hj]
    exact h
  have up : StrictMono (clock x.o ∘ x.row.y) := x.sorted
  have lj (j : Fin width) : offset x.o (x.row.x (s.slot (z-1))) < offset x.o (pick x.o l₀ j) := by
    rw [pick_offset fit]
    have := offset_mono x.o (x.row.first (lt le_rfl (by omega : z-1 < x.l+k+1)))
    omega
  have hj (j : Fin width) : offset x.o (pick x.o l₀ j) < offset x.o (x.row.y (s.slot (m+1))) := by
    rw [pick_offset fit]
    have := offset_mono x.o (up (lt (by omega) (by omega : x.l < m+1)))
    have := j.isLt
    omega
  have deep : l.core ⊆ g.core := a.core_mono u w v (by omega) be ed
  refine Inside.of_outer u o w hc pos (by omega) ed x.core ?_ edges ?_ ⟨x.o,pick_mono fit⟩
    (fun i _ j => congrFun (congrFun start i) j) (fun i _ j => congrFun (congrFun stop i) j)
    (fun i _ j => congrFun (congrFun mid i) j) (fun i hi j v m =>
      (C.wheel i).sub j ((blocks i hi.le j).subset m)) ?_
  · exact Set.union_subset ((y.left_sub hc (by omega) hk).trans Set.inter_subset_left) sub
  · rw [Set.disjoint_left]
    rintro p (q | q) r
    · have t := v.strict u.nest o hc (by omega) (by omega) (deep r)
      exact t.2 (Halo.common h ⟨t.1,(y.left_sub hc (by omega) hk q).2⟩)
    have t := y.ring_last u o v hc (by omega) (by omega) (deep r) q
    exact (w.strict u.nest v (by omega) be ed.le r).2 t
  intro j
  -- Join the last row and the bare rim to the end of the column.
  let B := Active.install N ring two cross eq clean
  obtain ⟨A₀,-,conn₀,row,bare,off⟩ := B.outer_part
  obtain ⟨keep,conn⟩ := y.gap_column u o v hc (by omega) (by omega) (lj j) (hj j)
  have later := full_mono (U := a.U) (b := b) (u := pick x.o l₀ j) (by omega : c ≤ c+δ)
  have stop' : C.stop (δ-1) j = a.U.stop (c+δ-1) (pick x.o l₀ j) := by
    rw [congrFun (congrFun stop _) j]
    congr 1
    omega
  have gate : C.stop (δ-1) j ∈ A₀ := row (C.stop_rim pos le_rfl j)
  have gate' : C.stop (δ-1) j ∈ a.U.fullColumn (c+δ) b (pick x.o l₀ j) := by
    rw [stop']
    exact .inl ⟨c+δ,le_rfl,by omega,.inl (a.U.stop_block (by omega) (by omega) _)⟩
  refine ⟨A₀ ∪ a.U.fullColumn (c+δ) b (pick x.o l₀ j),
    induce_union_connected conn₀.preconnected (conn _ (by omega) (by omega)).preconnected
      ⟨_,gate,gate'⟩,?_,.inl gate,?_⟩
  · rintro p ⟨q,r⟩
    rcases a.column_cut u v (by omega) be ed.le r with r' | ⟨r',out⟩
    · exact .inr r'
    refine (out ?_).elim
    rcases q with q | q
    · have t := v.strict u.nest o hc (by omega) (by omega) r'
      exact (t.2 (Halo.common h ⟨t.1,(y.left_sub hc (by omega) hk q).2⟩)).elim
    exact y.ring_last u o v hc (by omega) (by omega) r' q
  intro i hi iδ
  refine Set.disjoint_union_left.mpr ⟨off i hi iδ,?_⟩
  rw [Set.disjoint_left]
  intro p q r
  obtain ⟨_,_,L,arch,sub'⟩ := rims i iδ.le
  -- The column ends lie beyond row c+δ, and the concentric path does not.
  obtain ⟨hq,oq⟩ := u.nest.orient (c+δ) (by omega) (by omega)
  have inq : p ∈ hq.core := by
    rcases q with q | q
    · exact a.private_core oq (by omega) le_rfl (by omega : c+δ < b) (by omega) _ (.inr q)
    exact oq.behind u.nest (by omega) (by omega) (by omega) ((a.U.wheel b).sub _ q)
  have core := face_core _ y.sectors.roll.split (keep (later q))
  have rim (t : p ∈ x.rung.T) : False := by
    have := face_strip (x := x) Set.Subset.rfl ⟨core,t⟩
    exact (oq.strict u.nest o hc (by omega) (by omega) inq).2 this
  rcases sub' r with ((r | r) | r) | r
  · exact Set.disjoint_left.mp (Arch.clear arch oq hc (by omega) (by omega)) r inq
  · exact rim (F.left_sub r)
  · exact Set.disjoint_left.mp y.sectors.roll.opposite (keep (later q)) r
  exact rim (F.right_sub r)

end Crown

#print axioms Crown.gap_column
#print axioms Crown.inside
end GNRS.Tiles
