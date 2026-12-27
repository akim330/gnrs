import Proofs.Combinatorics.GNRSJoiningSector
import Proofs.Combinatorics.GNRSGluingSeam

/-!
# The two sectors of an annulus at one end of a strip

The mouth of the middle strip is an arc W of the outer rim, from p to p'.
Two cuts from inside W to the inner rim divide the annulus. The short
sector extends the strip. The long sector is left for the new ring.

A `Fork` records this without an orientation, so that a reversed strip
can use the same statements. Its arc `far` leads from p to p' along both
cuts and the long way around the inner rim.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Set Round Depth Depth.Strip List Column Flat Flat.Channel Flat.Channel.Fan

section Def
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Column.Rotation G} {S : Set V}
  {L O W : List V} {p p' : V}

structure Fork (C : Sheet D S L) (H : Sheet D S O) (p p' : V) (W : List V) where
  before : List V
  middle : List V
  after : List V
  /-- The two cuts lead from u to i and from v to j. -/
  u : V
  v : V
  i : V
  j : V
  first : List V
  second : List V
  /-- The inner rim is i, `short`, j, `long`. -/
  short : List V
  long : List V
  near : Set V
  rest : Set V
  nearG : SimpleGraph V
  restG : SimpleGraph V
  mouth : W = before ++ u :: (middle ++ v :: after)
  inner : Surface.Same O (two i short j long)
  row : Row nearG near u middle v second j short.reverse i first.reverse
  cover : near ∪ rest = C.zone H
  meet : near ∩ rest =
    nodes (Depth.segment u first i) ∪ nodes (Depth.segment v second j)
  tiles : nearG ⊔ restG = C.strip H
  near_in : ∀ ⦃x y⦄, nearG.Adj x y → x ∈ near
  rest_in : ∀ ⦃x y⦄, restG.Adj x y → x ∈ rest
  top : near ∩ nodes L = nodes (Depth.segment u middle v)
  low : near ∩ H.face = nodes (Depth.segment i short j)
  rest_low : rest ∩ H.face = nodes (Depth.segment j long i)

namespace Fork
variable {C : Sheet D S L} {H : Sheet D S O} (f : Fork C H p p' W)

/-- The new inner boundary at this end of the strip. -/
def far : List V := f.before ++ f.u :: (f.first ++ f.i :: (f.long.reverse ++
  f.j :: (f.second.reverse ++ f.v :: f.after)))

omit [Fintype V] in
theorem segment_back (x y : V) (X : List V) :
    nodes (Depth.segment y X.reverse x) = nodes (Depth.segment x X y) := by
  ext z; simp [Depth.segment]; tauto

/-- Read the strip from the other side. -/
def flip : Fork C H p' p W.reverse where
  before := f.after.reverse
  middle := f.middle.reverse
  after := f.before.reverse
  u := f.v
  v := f.u
  i := f.j
  j := f.i
  first := f.second
  second := f.first
  short := f.short.reverse
  long := f.long.reverse
  near := f.near
  rest := f.rest
  nearG := f.nearG
  restG := f.restG
  mouth := (congrArg List.reverse f.mouth).trans (by simp)
  inner := by
    have t : (two f.i f.short f.j f.long).reverse ~r
        two f.j f.short.reverse f.i f.long.reverse := by
      have := List.isRotated_append (l := f.long.reverse)
        (l' := f.j :: (f.short.reverse ++ [f.i]))
      simpa [two] using this
    rcases f.inner with s | s
    · exact .inr (s.reverse.trans t)
    exact .inl ((by simpa using s.reverse : O ~r _).trans t)
  row := by simpa using f.row.reflect
  cover := f.cover
  meet := by rw [f.meet,Set.union_comm]
  tiles := f.tiles
  near_in := f.near_in
  rest_in := f.rest_in
  top := by rw [f.top,segment_back]
  low := by rw [f.low,segment_back]
  rest_low := by rw [f.rest_low,segment_back]

theorem flip_far : f.flip.far = f.far.reverse := by simp [far,flip]

end Fork
end Def

section Common
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Column.Rotation G} {S : Set V}
  {L O U W X Y P Q : List V} {a b c d : V} {C : Sheet D S L} {H : Sheet D S O}

omit [Fintype V] in
/-- Complementary arcs share only their ends. -/
theorem arcs_common (nd : (two a U b W).Nodup) {x : V} (h : x ∈ nodes (Depth.segment a U b))
    (k : x ∈ nodes (Depth.segment b W a)) : x = a ∨ x = b := by
  simp only [two,List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons] at nd
  simp only [Depth.segment,mem_nodes,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
    at h k
  rcases h with h | h | h
  · exact .inl h
  · rcases k with k | k | k
    · exact .inr k
    · exact (nd.2.2.2 x h x (.inr k) rfl).elim
    exact .inl k
  exact .inr h

/-- The two sectors share only the two cuts. -/
theorem sectors_common (r : C.Cuts H a b c d U W X Y P Q)
    (s : C.Split H r.sheet r.flip.sheet) :
    r.sheet.face ∩ r.flip.sheet.face =
      nodes (Depth.segment a P c) ∪ nodes (Depth.segment b Q d) := by
  rw [s.meet,Sheet.Cuts.nodes_quad,Sheet.Cuts.nodes_quad]
  apply Set.Subset.antisymm
  · rintro x ⟨m,k⟩
    have ends (x y : V) (X : List V) : x ∈ nodes (Depth.segment x X y) ∧
        y ∈ nodes (Depth.segment x X y) := by simp [Depth.segment]
    have body {x y z : V} {X : List V} (h : z ∈ nodes X) : z ∈ nodes (Depth.segment x X y) := by
      simp [Depth.segment,mem_nodes.mp h]
    rcases m with (m|m)|(m|m)
    · rcases k with (k|k)|(k|k)
      · rcases arcs_common r.outer_nd m k with rfl | rfl
        · exact .inl (ends _ _ _).1
        exact .inr (ends _ _ _).1
      · exact (Set.disjoint_left.mp r.sep (r.upper m) (r.flip.lower k)).elim
      · exact .inr (body k)
      exact .inl (body k)
    · rcases k with (k|k)|(k|k)
      · exact (Set.disjoint_left.mp r.sep (r.flip.upper k) (r.lower m)).elim
      · rcases arcs_common r.inner_nd m k with rfl | rfl
        · exact .inl (ends _ _ _).2
        exact .inr (ends _ _ _).2
      · exact .inr (body k)
      exact .inl (body k)
    · exact .inl (body m)
    exact .inr (body m)
  have split {x y z : V} {X : List V} (h : z ∈ nodes (Depth.segment x X y)) :
      z = x ∨ z ∈ nodes X ∨ z = y := by
    simp [Depth.segment] at h; tauto
  rintro x (m|m)
  · rcases split m with rfl | m | rfl
    · exact ⟨.inl (.inl (by simp [Depth.segment])),.inl (.inl (by simp [Depth.segment]))⟩
    · exact ⟨.inr (.inl m),.inr (.inr m)⟩
    exact ⟨.inl (.inr (by simp [Depth.segment])),.inl (.inr (by simp [Depth.segment]))⟩
  rcases split m with rfl | m | rfl
  · exact ⟨.inl (.inl (by simp [Depth.segment])),.inl (.inl (by simp [Depth.segment]))⟩
  · exact ⟨.inr (.inr m),.inr (.inl m)⟩
  exact ⟨.inl (.inr (by simp [Depth.segment])),.inl (.inr (by simp [Depth.segment]))⟩

end Common

section Build
variable {V : Type*} [Fintype V] {G P : SimpleGraph V} {Z K R : Set V} {n d a b q : ℕ}
  {D : Column.Rotation P} {U : Channel P n d} {o : Fin n} {X Y : Bank n}
  {l : Halo G Z K R D (U.wheel a).rim} {h : Halo G Z K R D (U.wheel b).rim}
  {conn : Biconnected P K}

/-- The graph of the long sector. -/
abbrev loneTile (s : Lune l h conn o q X Y) : SimpleGraph V :=
  tile s.graph s.face (U.sectorRim a b X.spare Y.spare s.A s.O s.M s.N)

/-- The two spare columns give a fork. Its mouth runs from the outer
corner of Y to the outer corner of X. -/
def _root_.GNRS.Flat.Lune.fork (s : Lune l h conn o q X Y) :
    Fork (l.sheet conn) (h.sheet conn) (U.stop (a-1) Y.outer) (U.stop (a-1) X.outer)
      (s.span.after ++ U.start a Y.spare :: (s.B ++ U.start a X.spare :: s.span.before)) where
  before := s.span.after
  middle := s.B
  after := s.span.before
  u := U.start a Y.spare
  v := U.start a X.spare
  i := U.stop (b-1) Y.spare
  j := U.stop (b-1) X.spare
  first := s.N
  second := s.M
  short := s.I
  long := s.O
  near := s.cuts.flip.sheet.face
  rest := s.face
  nearG := sectorTile s.cuts.flip
  restG := loneTile s
  mouth := rfl
  inner := .inl s.cuts.flip.inner
  row := by simpa using (sector_row s.cuts.flip conn).reflect.quarter.quarter
  cover := by rw [Set.union_comm]; exact s.split.union s.cuts.sep
  meet := by
    rw [Set.inter_comm,sectors_common s.cuts s.split,Set.union_comm]
  tiles := by rw [sup_comm]; exact s.split.tiles
  near_in := fun _ _ e => e.elim (fun e => e.2.1)
    fun e => s.cuts.flip.sheet.rim (e.2.elim (fun n => n.left) fun n => n.right)
  rest_in := fun _ _ e => e.elim (fun e => e.2.1)
    fun e => s.cuts.sheet.rim (e.2.elim (fun n => n.left) fun n => n.right)
  top := sector_outer s.cuts.flip s.split.swap
  low := by
    rw [← sector_inner s.cuts.flip s.split.swap]
    ext x
    exact ⟨fun ⟨m,t⟩ => ⟨m,s.split.swap.inner.subset ⟨m,t⟩ |>.2⟩,
      fun ⟨m,t⟩ => ⟨m,(h.sheet conn).rim t⟩⟩
  rest_low := by
    rw [← sector_inner s.cuts s.split]
    ext x
    exact ⟨fun ⟨m,t⟩ => ⟨m,s.split.inner.subset ⟨m,t⟩ |>.2⟩,
      fun ⟨m,t⟩ => ⟨m,(h.sheet conn).rim t⟩⟩

theorem _root_.GNRS.Flat.Lune.fork_far (s : Lune l h conn o q X Y) : s.fork.far = s.far := rfl

end Build
#print axioms Fork.flip_far
#print axioms arcs_common
#print axioms sectors_common
#print axioms GNRS.Flat.Lune.fork
#print axioms GNRS.Flat.Lune.fork_far
end GNRS.Tiles
