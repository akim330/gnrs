import Proofs.Combinatorics.GNRSJoiningFork
import Proofs.Combinatorics.GNRSOpeningFar

/-!
# Columns in the short sector of an annulus

A column strictly between the two spare columns, on the side of the strip,
misses the long sector. From any vertex of the long sector one can follow
a connected set of the strip, here a column, until the new inner boundary
is reached.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth List Column Channel Channel.Fan Tiles

variable {V : Type*} [Fintype V] {G P : SimpleGraph V} {Z K R : Set V} {n d a b q : ℕ}
  {D : Column.Rotation P} {U : Channel P n d} {o : Fin n} {X Y : Bank n}
  {l : Halo G Z K R D (U.wheel a).rim} {h : Halo G Z K R D (U.wheel b).rim}
  {conn : Biconnected P K}

/-- A column between Y and X on the side of the strip misses the long
sector. -/
theorem Lune.short_column (s : Lune l h conn o q X Y) (pa : 1 ≤ a) {v u : Fin n}
    (lo : offset v Y.spare < offset v u) (hi : offset v u < offset v X.spare) :
    Disjoint (U.fullColumn a b u) s.face := by
  have ab : a < b := (Nat.le_add_right _ _).trans_lt s.low
  have into := (full_keep s.cuts.flip s.split.swap s.fit pa ab s.high.le s.east s.west lo hi).1
  have away {w : Fin n} (ne : u ≠ w) : Disjoint (U.fullColumn a b u) (U.privatePath a b w) :=
    (U.full_apart s.high.le ne).mono_right (private_full (by omega) s.high.le)
  refine Set.disjoint_left.mpr fun z m t => ?_
  rcases (sectors_common s.cuts s.split).subset ⟨t,into m⟩ with c | c
  · exact Set.disjoint_left.mp (away fun e => hi.ne (congrArg (offset v) e)) m (s.west c)
  exact Set.disjoint_left.mp (away fun e => lo.ne (congrArg (offset v) e.symm)) m (s.east c)

/-- A column between the rows a and b, starting at a later row, is
connected in the strip of the two disks. -/
theorem column_strip (conn : Biconnected P K)
    (fit : U.band a (b-a) ⊆ (l.sheet conn).zone (h.sheet conn)) {r : ℕ} (pr : 1 ≤ a)
    (ar : a ≤ r) (rb : r < b) (bd : b ≤ d) (u : Fin n) :
    (((l.sheet conn).strip (h.sheet conn)).induce (U.fullColumn r b u)).Connected := by
  have sub := full_band (U := U) (u := u) (ar.trans rb.le)
  have c := U.thin.full_conn rb bd u
  rw [thin_full bd] at c
  exact c.mono fun x y e => strip_live (ar.trans_lt rb) bd fit
    ⟨e,sub (full_mono ar x.property),sub (full_mono ar y.property)⟩

/-- Follow a connected set of the strip from the long sector until the
new inner boundary is met. -/
theorem _root_.GNRS.Tiles.Fork.reach_far {D : Column.Rotation P} {S : Set V} {L O W : List V}
    {p p' x z : V} {C : Sheet D S L} {H : Sheet D S O} (f : Fork C H p p' W) {Q : Set V}
    (conn : ((C.strip H).induce Q).Connected) (hz : z ∈ Q) (deep : z ∈ H.face)
    (hx : x ∈ Q) (m : x ∈ f.rest) :
    ∃ B ⊆ Q, (f.restG.induce B).Connected ∧ x ∈ B ∧ (B ∩ nodes f.far).Nonempty := by
  have cut : f.near ∩ f.rest ⊆ nodes f.far := by
    rw [f.meet]
    intro x m
    simp only [Depth.segment,Fork.far,Set.mem_union,mem_nodes,List.mem_cons,List.mem_append,
      List.mem_reverse,List.not_mem_nil,or_false] at m ⊢
    tauto
  have low : f.rest ∩ H.face ⊆ nodes f.far := by
    rw [f.rest_low]
    intro x m
    simp only [Depth.segment,Fork.far,mem_nodes,List.mem_cons,List.mem_append,
      List.mem_reverse,List.not_mem_nil,or_false] at m ⊢
    tauto
  obtain ⟨w⟩ := conn.preconnected ⟨x,hx⟩ ⟨z,hz⟩
  -- Walk towards z and stop at the first vertex on the new boundary.
  have go : ∀ (u v : Q), ((C.strip H).induce Q).Walk u v → v.val ∈ H.face → u.val ∈ f.rest →
      ∃ B ⊆ Q, (f.restG.induce B).Connected ∧ u.val ∈ B ∧ (B ∩ nodes f.far).Nonempty := by
    intro u v w
    induction w with
    | nil =>
      intro d m
      exact ⟨{_},Set.singleton_subset_iff.mpr (Subtype.property _),point _ _,rfl,
        _,rfl,low ⟨m,d⟩⟩
    | @cons u y v e w ih =>
      intro d m
      by_cases t : u.val ∈ nodes f.far
      · exact ⟨{u.val},Set.singleton_subset_iff.mpr u.property,point _ _,rfl,_,rfl,t⟩
      have e' : (f.nearG ⊔ f.restG).Adj u.val y.val := by rw [f.tiles]; exact e
      have edge : f.restG.Adj u.val y.val :=
        e'.resolve_left fun q => t (cut ⟨f.near_in q,m⟩)
      obtain ⟨B,sub,c,hy,far⟩ := ih d (f.rest_in edge.symm)
      refine ⟨insert u.val B,Set.insert_subset u.property sub,?_,.inl rfl,
        far.mono (Set.inter_subset_inter_left _ (Set.subset_insert _ _))⟩
      exact insert_connected c hy edge
  exact go _ _ w deep m

#print axioms Lune.short_column
#print axioms column_strip
#print axioms GNRS.Tiles.Fork.reach_far
end GNRS.Flat
