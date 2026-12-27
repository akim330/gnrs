import Proofs.Combinatorics.GNRSColumnIntrinsic
import Proofs.Combinatorics.GNRSColumnSeparationOverlap

/-!
# The geometry of shifted radial cells

This is the cell argument of `geometry.tex`, lines 307–416 of the pinned
planar proof. Restrict a band component to a half-open radial layer, then
take components again. The resulting column sets partition representatives
in that layer. An edge leaving the cell marks an entire frontier column.

The two portals need not be close to one another for the whole high
component. We use a word *in this layer* to exhibit adjacent columns near
the two different portals if neither single portal suffices. Thus the
diameter is measured intrinsically in the band, allowing paths that leave
the cell. No attainment assumption on the band is needed.
-/

noncomputable section
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Separation.Packing

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ} (S : Region D I)
  {i j k : R.Index} {q δ ρ r : ℝ}

/-- A layer with lower threshold q and width δ, restricted to one
connected component. Low or high starting columns give the empty set. -/
def cell (q δ : ℝ) (i : R.Index) : Set R.Index :=
  {j | Word (D.bandGraph I).Adj (fun v => S.b v ∈ Set.Ico q (q + δ)) i j}

/-- All heights of each column with an edge leaving the cell. -/
def frontier (C : Set R.Index) : Set S.Point :=
  {z | z.col ∈ C ∧ ∃ j, (D.bandGraph I).Adj z.col j ∧ j ∉ C}

/-- Strict radial interior at the margin used for the current test. -/
def padded (q δ ρ : ℝ) (i : R.Index) : Prop :=
  q + ρ < S.b i ∧ S.b i < q + δ - ρ

/-- At midheight two adjacent columns are at distance at most the band
width, by transferring up or down to any common switch. -/
lemma adjacent_dist (e : (D.bandGraph I).Adj i j) :
    dist (S.mid i) (S.mid j) ≤ S.a := by
  obtain ⟨_, t, ht, sw⟩ := e
  have p := Links.Travel.vertical (D := D.links) (a := i) (.start S.band.mid) ht
  refine (((p.cross sw).vertical S.band.mid).bounds S.B).trans ?_
  rw [abs_sub_comm t]
  linarith only [S.band.width t ht]

/-- Every neighbor of a column reachable from the source is reachable. -/
lemma adjacent_here (hi : S.Here i) (e : (D.bandGraph I).Adj i j) :
    S.Here j := by
  obtain ⟨r,p⟩ := hi
  obtain ⟨_,t,ht,sw⟩ := e
  exact ⟨_, ((p.vertical ht).cross sw).vertical S.band.mid⟩

variable {S} {x y w : S.Point}

namespace cell

lemma self (h : S.b i ∈ Set.Ico q (q+δ)) : i ∈ S.cell q δ i := ⟨h,.refl⟩

lemma layer (h : j ∈ S.cell q δ i) : S.b j ∈ Set.Ico q (q+δ) :=
  Word.finish (E := (D.bandGraph I).Adj) (P := fun v => S.b v ∈ Set.Ico q (q+δ))
    (x := i) (y := j) h

lemma closed (h : j ∈ S.cell q δ i) (e : (D.bandGraph I).Adj j k)
    (hk : S.b k ∈ Set.Ico q (q+δ)) : k ∈ S.cell q δ i :=
  ⟨h.1,h.2.tail ⟨layer h,e,hk⟩⟩

/-- Changing a representative within a layer component gives the
same set, so a cell-dependent coin is genuinely shared. -/
lemma eq (h : j ∈ S.cell q δ i) : S.cell q δ i = S.cell q δ j := by
  change Word (D.bandGraph I).Adj (fun v => S.b v ∈ Set.Ico q (q+δ)) i j at h
  have rev := h.reverse (fun _ _ e => e.symm)
  exact Set.ext fun _ => ⟨fun p => rev.join p, fun p => h.join p⟩

lemma here (hi : S.Here i) (h : j ∈ S.cell q δ i) : S.Here j := by
  obtain ⟨_,p⟩ := h
  induction p with
  | refl => exact hi
  | tail _ e ih => exact S.adjacent_here ih e.2.1

/-- Every intermediate column belongs to the same layer component
by taking the prefix ending there. -/
lemma word (h : j ∈ S.cell q δ i) :
    Word (D.bandGraph I).Adj (· ∈ S.cell q δ i) i j := by
  obtain ⟨hi,p⟩ := h
  induction p with
  | refl => exact ⟨⟨hi,.refl⟩,.refl⟩
  | tail _ e ih => exact ⟨ih.1,ih.2.tail ⟨ih.finish,e.2.1,closed ih.finish e.2.1 e.2.2⟩⟩

/-- Any two members share the same high component at the lower
threshold of the layer. -/
lemma shared (h : j ∈ S.cell q δ i) : S.port q i = S.port q j := by
  change Word (D.bandGraph I).Adj (fun v => S.b v ∈ Set.Ico q (q+δ)) i j at h
  have highmem : j ∈ S.node q i := h.weaken (fun _ v => v.1)
  exact congrArg (S.portals q) (high.eq highmem)

/-- At every column of the layer one of the same two portals is
accessible at cost at most the layer width plus 202 band widths. -/
lemma cover (hi : S.Here i) (pos : S.a/2 < q) (h : j ∈ S.cell q δ i) :
    ∃ b, dist (S.mid (S.port q i b)) (S.mid j) ≤ δ + 202*S.a := by
  obtain ⟨b,hb⟩ := S.approach (here hi h) (layer h).1 (.inr pos)
  rw [shared h]
  exact ⟨b, by linarith only [hb,(layer h).2]⟩

/-- If the last column is far from the first portal used, take the
first step leaving its ball. It gives a short connection to the other
portal. No limiting argument about the union of two balls is needed. -/
lemma middle (hi : S.Here i) (pos : S.a/2 < q) (h : j ∈ S.cell q δ i) :
    dist (S.mid i) (S.mid j) ≤ 4*δ + 809*S.a := by
  let P := fun b => S.mid (S.port q i b)
  let d := δ + 202*S.a
  obtain ⟨b,start⟩ := cover hi pos (self (S := S) (i := i) (q := q) (δ := δ) h.1)
  change dist (P b) (S.mid i) ≤ d at start
  have dpos := dist_nonneg.trans start
  by_cases stop : dist (P b) (S.mid j) ≤ d
  · have bound := dist_triangle_left (S.mid i) (S.mid j) (P b)
    unfold d at *
    linarith only [bound,start,stop,dpos,S.band.pos]
  let near := fun k => dist (P b) (S.mid k) ≤ d
  obtain ⟨u,v,_,hv,e,hu,far⟩ := (word h).exit near start stop
  obtain ⟨c,next⟩ := cover hi pos hv
  obtain ⟨f,last⟩ := cover hi pos h
  have cb : c ≠ b := by intro z; subst c; exact far next
  have fb : f ≠ b := by intro z; subst f; exact stop last
  have cf : c = f := by
    clear * - cb fb
    cases b <;> cases c <;> cases f <;> simp_all
  subst f
  change dist (P b) (S.mid u) ≤ d at hu
  change dist (P c) (S.mid v) ≤ d at next
  change dist (P c) (S.mid j) ≤ d at last
  unfold d at *
  linarith only [start,hu,next,last,S.adjacent_dist e,
    dist_triangle_left (S.mid i) (S.mid u) (P b),
    dist_triangle_left (S.mid v) (S.mid j) (P c),
    dist_triangle4 (S.mid i) (S.mid u) (S.mid v) (S.mid j)]

/-- The weak diameter bound applies to all representatives with
column in this cell. Near the very first level use the source itself. -/
theorem diameter (thin : 1000*S.a ≤ δ) (hi : S.Here i)
    (hx : x.col ∈ S.cell q δ i) (hy : y.col ∈ S.cell q δ i) : dist x y < 10*δ := by
  have edge : dist (S.mid x.col) (S.mid y.col) ≤ 4*δ + 809*S.a := by
    rcases le_or_gt q (S.a/2) with low | high
    · have ax := (layer hx).2
      have ay := (layer hy).2
      rw [S.radial_dist] at ax ay
      linarith only [ax,ay,low,thin,S.band.pos,
        dist_triangle_left (S.mid x.col) (S.mid y.col) (S.mid S.u)]
    rw [eq hx] at hy
    exact middle (here hi hx) high hy
  have a := S.vertical x
  rw [dist_comm] at a
  linarith only [a,edge,S.vertical y,thin,S.band.pos,
    dist_triangle4 x (S.mid x.col) (S.mid y.col) y]
end cell

/-- The projection of the entire closed ball is connected. Every
column of the witness word is realized by a point of that very ball. -/
lemma ball_word (hy : y ∈ ball x ρ) :
    Word (D.bandGraph I).Adj (fun i => ∃ z ∈ ball x ρ, z.col = i) x.col y.col := by
  obtain ⟨r,hr,p⟩ := hy
  refine (visits p).weaken ?_
  rintro i ⟨h,a,b,hh,pre,post,eq⟩
  exact ⟨⟨i,h,hh⟩,⟨a,by linarith only [hr,eq,(abs_nonneg _).trans post.height],pre⟩,rfl⟩

/-- A ball crossing any cell boundary meets the frontier inside that
same ball, even if its center is outside the cell. -/
theorem ball_frontier {C : Set R.Index} (hw : w ∈ ball x ρ) (hy : y ∈ ball x ρ)
    (inside : w.col ∈ C) (outside : y.col ∉ C) :
    ∃ z ∈ S.frontier C, z ∈ ball x ρ ∧ dist w z ≤ 2*ρ := by
  have path := ((ball_word hw).reverse (fun _ _ e => e.symm)).join (ball_word hy)
  obtain ⟨u,v,⟨z,hz,rfl⟩,_,e,hu,hv⟩ := path.exit (· ∈ C) inside outside
  obtain ⟨r,bound,p⟩ := between hw hz
  exact ⟨z,⟨hu,v,e,hv⟩,hz,(p.bounds S.B).trans bound⟩

/-- Radial levels at two arbitrary column representatives differ by
at most their distance plus the width of the band. -/
lemma spread_dist (x y : S.Point) :
    S.b y.col ≤ S.b x.col + dist x y + S.a := by
  rw [S.radial_dist,S.radial_dist]
  have a := S.vertical y
  rw [dist_comm] at a
  linarith only [a,S.vertical x,dist_triangle4 (S.mid x.col) x y (S.mid y.col),
    dist_triangle (S.mid S.u) (S.mid x.col) (S.mid y.col)]

namespace padded

/-- Every column reachable within the prescribed radius stays in the
layer. The same holds for all representatives of each point reached. -/
theorem inside (pad : S.padded q δ (ρ + 2*S.a) x.col) (hy : y ∈ ball x ρ) :
    y.col ∈ S.cell q δ x.col := by
  refine (ball_word hy).weaken (Q := fun i => S.b i ∈ Set.Ico q (q + δ)) ?_
  rintro i ⟨z,⟨r,hr,p⟩,rfl⟩
  have h : dist x z ≤ ρ := (p.bounds S.B).trans hr
  have h' := spread_dist z x
  rw [dist_comm z] at h'
  exact ⟨by linarith only [pad.1,h,h',S.band.pos],
    by linarith only [pad.2,h,spread_dist x z,S.band.pos]⟩

/-- A radial interior cannot reach its frontier cheaply. Its neighbor
outside the cell would satisfy the same layer test, a contradiction. -/
theorem frontier_dist (pad : S.padded q δ (ρ + 2*S.a) x.col)
    (hy : y ∈ S.frontier (S.cell q δ i)) : ρ < dist x y := by
  obtain ⟨mem,j,e,out⟩ := hy
  by_contra! short
  apply out
  apply cell.closed mem e
  have a : S.b y.col ≤ S.b j + S.a := S.band.adjacent e
  have b : S.b j ≤ S.b y.col + S.a := S.band.adjacent e.symm
  have h := spread_dist y x
  rw [dist_comm y] at h
  exact ⟨by linarith only [pad.1,short,a,h], by linarith only [pad.2,short,b,spread_dist x y]⟩

/-- Distinct cells require separation. The cap only needs to dominate
the radius; in particular disconnected columns are allowed. -/
theorem separated (pad : S.padded q δ (ρ + 2*S.a) x.col) (room : ρ ≤ S.B)
    (hy : y.col ∉ S.cell q δ x.col) : ρ ≤ dist x y := by
  refine Links.le_capped room ?_
  exact fun r path => le_of_not_gt fun short => hy (pad.inside ⟨r,short.le,path⟩)

end padded

/-- The numerical margin used for both width-D main cells and
width-g seed groups absorbs two band widths. -/
theorem padded.margin (h : S.padded q δ (δ/50) i) (thin : 1000*S.a ≤ δ) :
    S.padded q δ (δ/100 + 2*S.a) i :=
  ⟨by linarith only [h.1,thin,S.band.pos],by linarith only [h.2,thin,S.band.pos]⟩

/-- A padded point belongs to its own layer component. -/
theorem padded.member (h : S.padded q δ ρ i) (nonneg : 0 ≤ ρ) :
    i ∈ S.cell q δ i :=
  cell.self ⟨by linarith only [h.1,nonneg],by linarith only [h.2,nonneg]⟩

#print axioms adjacent_dist
#print axioms adjacent_here
#print axioms cell.self
#print axioms cell.layer
#print axioms cell.closed
#print axioms cell.eq
#print axioms cell.here
#print axioms cell.word
#print axioms cell.shared
#print axioms cell.cover
#print axioms cell.middle
#print axioms cell.diameter
#print axioms ball_word
#print axioms ball_frontier
#print axioms spread_dist
#print axioms padded.inside
#print axioms padded.frontier_dist
#print axioms padded.separated
#print axioms padded.margin
#print axioms padded.member

end GNRS.Column.Root.Contour.Region
