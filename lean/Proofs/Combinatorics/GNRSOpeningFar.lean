module

public import Proofs.Combinatorics.GNRSGluingSpan
public import Proofs.Combinatorics.GNRSGluingCollar
public import Proofs.Combinatorics.GNRSChannelRingClip
public import Proofs.Combinatorics.GNRSChannelRingDisjoint

/-!
# The end of a column in its sector

A column of the parent, taken together with its whole block on the last
row, stays in one sector of the annulus and is connected there. A
concentric path which turns back along columns before row q misses the
disk beyond row q.
-/

@[expose] public section

noncomputable section
namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List Tiles Round

section Column
variable {V : Type*} {G : SimpleGraph V} {n D a b q : ℕ}
  {U : Channel G n D} {o i j u : Fin n} {A B O I P Q : List V} {S : Set V}

theorem full_mono (h : a ≤ q) : U.fullColumn q b u ⊆ U.fullColumn a b u :=
  Set.union_subset_union_left _ fun _ ⟨r,l,t,m⟩ => ⟨r,h.trans l,t,m⟩

/-- A column with its last block is connected by edges of the channel. -/
theorem full_conn (ab : a < b) (bd : b ≤ D) (u : Fin n) :
    (G.induce (U.fullColumn a b u)).Connected := by
  have c := induce_union_connected (U.private_conn ab bd u).preconnected
    ((U.wheel b).line u).conn.preconnected ⟨_,.inl rfl,U.stop_block (by omega) bd u⟩
  have e : U.privatePath a b u ∪ nodes ((U.wheel b).block u) = U.fullColumn a b u := by
    apply Set.Subset.antisymm
    · exact Set.union_subset (private_full (by omega) bd) Set.subset_union_right
    exact Set.union_subset_union_left _ (Set.subset_insert _ _)
  rwa [e] at c

theorem full_band (ab : a ≤ b) : U.fullColumn a b u ⊆ U.band a (b-a) := by
  rintro z (⟨r,l,t,m|m⟩ | m)
  · exact .inl ⟨r,l,by omega,(U.wheel r).sub _ m⟩
  · exact .inr ⟨r,l,by omega,u,m⟩
  exact .inl ⟨b,ab,by omega,(U.wheel b).sub _ m⟩

theorem thin_full (bd : b ≤ D) : U.thin.fullColumn a b u = U.fullColumn a b u := by
  ext z
  constructor
  · rintro (⟨r,l,t,m⟩ | m)
    · have p : z ∈ U.thin.privatePath r (r+1) u := .inr ⟨r,le_rfl,by omega,m⟩
      rw [U.thin_private (by omega) (by omega)] at p
      rcases p with rfl | ⟨r',l',t',m'⟩
      · -- The thin channel has the same gate, on the next row.
        rcases m with m | m
        · rw [U.thin_block (by omega)] at m
          exact .inl ⟨r,l,t,.inl m⟩
        exact .inl ⟨r,l,t,.inr (by
          change _ ∈ nodes (U.mid (0+r) u) at m
          rwa [zero_add] at m)⟩
      exact .inl ⟨r',by omega,by omega,m'⟩
    exact .inr (by rwa [U.thin_block bd] at m)
  rintro (⟨r,l,t,m | m⟩ | m)
  · exact .inl ⟨r,l,t,.inl (by rwa [U.thin_block (by omega)])⟩
  · exact .inl ⟨r,l,t,.inr (by change _ ∈ nodes (U.mid (0+r) u); rwa [zero_add])⟩
  exact .inr (by rwa [U.thin_block bd])

variable [Fintype V] {D₀ : Column.Rotation G}
  {C : Sheet D₀ S (U.wheel a).rim} {H : Sheet D₀ S (U.wheel b).rim}

/-- The whole column strictly between the two cuts is in the sector. Each
later part of it is connected by edges of the sector. -/
theorem full_keep
    (r : C.Cuts H (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B O I P Q)
    (s : C.Split H r.sheet r.flip.sheet) (fit : U.band a (b-a) ⊆ C.zone H)
    (pa : 1 ≤ a) (ab : a < b) (bd : b ≤ D)
    (west : nodes (Depth.segment (U.start a i) P (U.stop (b-1) i)) ⊆ U.privatePath a b i)
    (east : nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j)) ⊆ U.privatePath a b j)
    (lo : offset o i < offset o u) (hi : offset o u < offset o j) :
    U.fullColumn a b u ⊆ r.sheet.face ∧ ∀ q, a ≤ q → q < b →
      ((sectorTile r).induce (U.fullColumn q b u)).Connected := by
  have sub := full_band (U := U) (u := u) ab.le
  have live (q) (aq : a ≤ q) (qb : q < b) :
      ((Steiner.internal U.sparse (U.band a (b-a))).induce (U.fullColumn q b u)).Connected := by
    have c := U.thin.full_conn qb bd u
    rw [thin_full bd] at c
    exact c.mono fun x y e =>
      ⟨e,sub (full_mono aq x.property),sub (full_mono aq y.property)⟩
  have away {w : Fin n} (ne : u ≠ w) : Disjoint (U.fullColumn a b u) (U.privatePath a b w) :=
    (U.full_apart bd ne).mono_right (private_full (by omega) bd)
  have skip : Disjoint (U.fullColumn a b u) (r.sheet.face ∩ r.flip.sheet.face) := by
    rw [r.meet s,← Depth.Strip.reverse,nodes_reverse,Set.disjoint_union_right]
    exact ⟨(away fun e => hi.ne (congrArg (offset o) e)).mono_right east,
      (away fun e => lo.ne (congrArg (offset o) e.symm)).mono_right west⟩
  have start : (U.fullColumn a b u ∩ r.sheet.face).Nonempty := by
    have m := U.stop_block pa (by omega) u
    have q := (U.wheel a).between_inner o lo hi (U.first _ (by omega) i)
      (U.first _ (by omega) j) r.outer m
    exact ⟨_,.inl ⟨a,le_rfl,ab,.inl m⟩,
      ((r.top_meet s).symm.subset (List.mem_cons_of_mem _ (List.mem_append_left _ q))).1⟩
  have cover := (strip_live ab bd fit).trans s.tiles.symm.le
  have into : U.fullColumn a b u ⊆ r.sheet.face \ r.flip.sheet.face :=
    local_subset (P := U.sectorRim a b i j A O P Q) (Q := U.sectorRim a b j i B I Q P)
      (fun _ h => r.sheet.rim h) (fun _ h => r.flip.sheet.rim h) cover
      (live a le_rfl ab) skip start
  refine ⟨into.trans Set.sdiff_subset,fun q aq qb => (live q aq qb).mono fun x y e => ?_⟩
  exact local_tile (P := U.sectorRim a b i j A O P Q) (Q := U.sectorRim a b j i B I Q P)
    (fun _ h => r.flip.sheet.rim h) cover
    (.inl ⟨e,into (full_mono aq x.property),into (full_mono aq y.property)⟩)

end Column

section Arch
variable {V : Type*} [Fintype V] {G P : SimpleGraph V} {Z K R : Set V} {D₀ : Column.Rotation P}
  {n D a r q : ℕ} {U : Channel P n D} {o x y : Fin n} {L : List V}
  {l : Halo G Z K R D₀ (U.wheel q).rim}

/-- Rows and radial paths before row q miss the disk beyond row q. -/
theorem column_early (v : Oriented U q l) (qd : q ≤ D) (rq : r ≤ q) (w : Fin n) :
    Disjoint (U.column a r w) l.core := by
  rw [Set.disjoint_left]
  rintro z ⟨s,-,t,m | m⟩ c
  · exact l.free (v.before s (by omega)) ((U.wheel s).sub _ m) c
  exact l.free (v.inward qd (by omega) w) m c

/-- A concentric path of row a+r misses the disk beyond a later row. -/
theorem Arch.clear (h : U.Arch o a r x y L) (v : Oriented U q l) (ha : 1 ≤ a) (qd : q ≤ D)
    (rq : a+r < q) : Disjoint (nodes L) l.core := by
  obtain ⟨Q,rfl,sub,-⟩ := h.shape
  rw [Set.disjoint_left]
  intro z m c
  simp only [mem_nodes,List.mem_append,List.mem_reverse] at m
  rcases m with (m | m) | m
  · exact Set.disjoint_left.mp (column_early v qd rq.le x)
      (U.track_sub ha (by omega) x m) c
  · obtain ⟨j,-,-,k⟩ := (U.wheel (a+r)).run_mem o (offset_lt o y) (sub.subset m)
    exact l.free (v.before (a+r) rq) ((U.wheel _).sub _ k) c
  exact Set.disjoint_left.mp (column_early v qd rq.le y)
    (U.track_sub ha (by omega) y m) c

end Arch
end GNRS.Flat.Channel
