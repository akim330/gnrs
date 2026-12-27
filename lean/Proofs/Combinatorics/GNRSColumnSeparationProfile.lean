import Proofs.Combinatorics.GNRSColumnSeparationCode
import Proofs.Combinatorics.GNRSColumnGeometryMetric

/-!
# The old distance field on a broad-band cell

The field may be capped in the old band K. At heights in the broad
band I, a *weak* sublevel through any column reaches the old source:
below the cap we project an attaining route, and at the cap we use
the root links irrespective of switch heights. These are precisely
the full-graph words required in the skipping-link argument.

The broad cap can be chosen above the old cap and above the current
scale. This avoids assumptions that different surviving pairs have
partners in the same broad component.
-/

noncomputable section
namespace GNRS.Column.Root
open SimpleGraph Separation.Packing

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I K : Set ℝ}
  {a i j : R.Index} {u t s r h B : ℝ}

namespace Links
variable {L : R.Links}

/-- Along any travel, distance to an old source increases by at most
the added cost, even when the initial distance is capped. -/
theorem Travel.field (p : L.Travel K i s j t r) :
    L.capped K a h B j t ≤ L.capped K a h B i s + r := by
  rw [← sub_le_iff_le_add]
  refine le_capped ((sub_le_self _ ((abs_nonneg _).trans p.height)).trans (L.capped_le ..)) ?_
  exact fun _ q => sub_le_iff_le_add.mpr ((q.join p).bounds B)

/-- A minimizing route supplies a weak sublevel word at one height.
At each visit the cost of returning to that height is at most the
remaining budget. -/
theorem Travel.weak (p : L.Travel K a h i s r) (ht : t ∈ K)
    (budget : r + |t-s| ≤ u) (B : ℝ) :
    Separation.Packing.Word (fun i j => ∃ v, L.Switch i j v)
      (fun i => L.capped K a h B i t ≤ u) a i := by
  induction p with
  | start ha =>
    exact ⟨((Travel.vertical (D := L) (a := a) (.start ha) ht).bounds B).trans budget,.refl⟩
  | @vertical i w s r p _ ih => exact ih (by linarith only [budget,abs_sub_le t s w])
  | @cross i j s r p sw ih =>
    have prior := ih budget
    exact ⟨prior.1,prior.2.tail ⟨prior.finish,⟨s,sw⟩,
      (((p.cross sw).vertical ht).bounds B).trans budget⟩⟩

end Links

namespace Contour
variable [Fintype V] (D)

theorem capped_word (closed : IsClosed K) (ht : t ∈ K) :
    Word (fun i j => ∃ s, D.links.Switch i j s)
      (fun k => D.links.capped K a h B k t ≤ D.links.capped K a h B i t) i a := by
  rcases (D.links.capped_le K a h B i t).eq_or_lt with cap | low
  · have all (k) := (D.links.capped_le K a h B k t).trans_eq cap.symm
    refine ⟨all i,Relation.ReflTransGen.mono ?_ i a
      (D.neighbors (R.reaches_root _) (R.reaches_root _))⟩
    exact fun v w e => ⟨all v,⟨0,.inl ⟨e.1,o,e.2.1,e.2.2,
      le_rfl,R.lengths.dist_nonneg R.connected _ _⟩⟩,all w⟩
  obtain ⟨r,er,hr⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) low
  rcases er with eq | p
  · exact (hr.ne eq).elim
  have shortest := Links.Travel.shortest p closed hr.le
  exact (shortest.weak ht (by simp) B).reverse
    (by rintro _ _ ⟨s,sw⟩; exact ⟨s,D.links.reverse_switch sw⟩)

/-- A weak sublevel in the rotated order ends at the distinguished
index zero. This works even when i is in another component of K. -/
theorem profile_word (closed : IsClosed K) (ht : t ∈ K) (a : R.Index) (h B : ℝ)
    (i : R.Index) :
    Word (D.coded a Set.univ)
      (fun n => D.links.capped K a h B (D.decode a n) t ≤
        D.links.capped K a h B (D.decode a (D.code a i)) t) (D.code a i) 0 := by
  rw [← D.code_zero a]
  apply Word.map (D.capped_word (a := a) (h := h) (B := B) closed ht) (D.code a)
  · rintro u v ⟨s,sw⟩
    exact D.coded_switch a sw
  · intro u hu
    simpa only [D.decode_code] using hu

namespace Region
variable {D} {S : Region D I} {x y : S.Point}

/-- Unrestricted metric on the underlying column representatives. -/
def point (x : S.Point) : R.Index × ℝ := (x.col,x.ht)

omit [Fintype V] in
/-- The unrestricted metric is dominated by the band cost before
capping. This transfers lower bounds up to the cap to the band. -/
lemma metric_le (room : r ≤ S.B) (far : r ≤ D.links.metric (point x) (point y)) :
    r ≤ dist x y :=
  Links.le_capped room (fun _ p => far.trans (D.links.metric_le p.route))

omit [Fintype V] in
/-- Below the cap, a bound on band distance transfers to the
unrestricted metric. -/
lemma metric_of_short (room : r < S.B) (near : dist x y ≤ r) :
    D.links.metric (point x) (point y) ≤ r := by
  by_contra! far
  have minBound : min S.B (D.links.metric (point x) (point y)) ≤ dist x y :=
    metric_le (min_le_left ..) (min_le_right ..)
  exact (lt_min room far).not_ge (minBound.trans near)

/-- The ordinary comparison field in which the packing test is
performed. Its old band contains the broad band. The source and cap
belong to the old chart, while the broad cap is auxiliary. -/
structure Old (S : Region D I) where
  K : Set ℝ
  closed : IsClosed K
  sub : I ⊆ K
  a : R.Index
  h : ℝ
  B : ℝ
  pos : 0 ≤ B
  room : B ≤ S.B

namespace Old
variable (P : S.Old)

def field (x : S.Point) := D.links.capped P.K P.a P.h P.B x.col x.ht

/-- Midheight profile using the order cut at the old source. -/
def level (n : ℕ) := D.links.capped P.K P.a P.h P.B (D.decode P.a n) S.m

omit [Fintype V] in
/-- Every point of every component satisfies the Lipschitz estimate.
When the broad cap is used, the old cap suffices. -/
theorem lip (x y : S.Point) : P.field x - P.field y ≤ dist x y := by
  have nn : 0 ≤ P.field y :=
    Links.le_capped P.pos fun _ p => (abs_nonneg _).trans p.height
  have max : P.field x ≤ P.B := D.links.capped_le ..
  refine Links.le_capped ((sub_le_self _ nn).trans (max.trans P.room)) ?_
  intro r p
  exact sub_le_iff_le_add'.mpr (p.back.enlarge P.sub).field

theorem transfer (x : S.Point) : |P.field x - P.level (D.code P.a x.col)| ≤ S.a := by
  rw [level, D.decode_code]
  have eq := Links.capped_lip (D := D.links) (a := P.a) (i := x.col)
    (h := P.h) (B := P.B) (P.sub S.band.mid) (P.sub x.mem)
  rw [abs_sub_comm x.ht] at eq
  exact eq.trans ((S.band.width x.ht x.mem).trans (by linarith only [S.band.pos]))

theorem sublevel (x : S.Point) :
    Word (D.coded P.a Set.univ) (fun n => P.level n ≤ P.level (D.code P.a x.col))
      (D.code P.a x.col) 0 :=
  D.profile_word P.closed (P.sub S.band.mid) P.a P.h P.B x.col

end Old

/-- Choose the auxiliary cap after all old-chart caps have been
fixed, without changing the specified source, band width or midpoint. -/
theorem wide_above (D : R.Contour) (a m M : ℝ) (u : R.Index)
    (pos : 0 < a) (mid : m ∈ I) (width : ∀ t ∈ I, |m-t| ≤ a/2) :
    ∃ S : Region D I, S.u = u ∧ S.m = m ∧ S.a = a ∧ S.Wide ∧ M < S.B := by
  obtain ⟨F,hu,hm,ha,w⟩ := wide_exists D u pos mid width
  let B := max (F.B + F.a) M + 1
  have large (i : R.Index) (r) (p : D.links.Travel I F.u F.m i F.m r) :
      D.radial I F.u F.m F.m B i + F.a < B := by
    obtain ⟨s,hs,q⟩ := w (F.mid F.u) (F.mid i) ⟨0,.start F.band.mid⟩ ⟨r,p⟩
    have bound : D.radial I F.u F.m F.m B i ≤ s := q.bounds B
    unfold B at *
    linarith only [bound,hs,le_max_left (F.B+F.a) M]
  have room : F.B < B := by
    unfold B
    linarith only [F.band.pos,le_max_left (F.B+F.a) M]
  let T : Region D I := ⟨F.u,F.m,F.a,B,⟨F.band.pos,F.band.source,F.band.mid,F.band.width⟩,
    F.room.trans room,large⟩
  refine ⟨T,hu,hm,ha,?_,lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)⟩
  intro x y hx hy
  obtain ⟨r,hr,p⟩ := w ⟨x.col,x.ht,x.mem⟩ ⟨y.col,y.ht,y.mem⟩ hx hy
  exact ⟨r,hr.trans room.le,p⟩

#print axioms Links.Travel.field
#print axioms Links.Travel.weak
#print axioms capped_word
#print axioms profile_word
#print axioms metric_le
#print axioms metric_of_short
#print axioms Old.lip
#print axioms Old.transfer
#print axioms Old.sublevel
#print axioms wide_above

end Region
end Contour
end GNRS.Column.Root
