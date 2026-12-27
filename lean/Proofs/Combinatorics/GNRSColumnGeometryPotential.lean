import Proofs.Combinatorics.GNRSColumnGeometryRoot
import Mathlib.Data.Fintype.Order

/-!
# Distance potentials on all heights of a rooted column

To rule out shortcuts, fix any original vertex q and extend d(q,·)
to every copy of the real line. Use a cone of slope one from each
ancestor and from the tip, taking the minimum. Above the common part
of two columns, no cone can improve on the one based at their last
common vertex when evaluated on the prefix. Therefore the minimum
agrees on every common-prefix switch. Tip values agree by symmetry.

This argument includes both unbounded tails, and it uses no drawing
or assumptions on the graph beyond those of `Root`. Mathlib's
`Finite.ciInf_le` and `le_ciInf` handle the finite minima.
-/

noncomputable section
namespace GNRS.Column.Root
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  (R : Root G l o) (q : V)

/-- Distance to the tip by the shorter of the two approaches. -/
def tipValue (c : R.Index) : ℝ :=
  min (distance G l q (R.base c) + R.armLength c)
    (distance G l q (R.base (R.mate c)) + R.armLength (R.mate c))

theorem tipValue_mate (c : R.Index) : R.tipValue q (R.mate c) = R.tipValue q c := by
  rw [tipValue, R.mate_mate, min_comm]
  rfl

/-- Each column carries marks for all ancestor vertices, plus a mark
for the tip even if it coincides in height with the last vertex. -/
abbrev Mark (c : R.Index) := Option {v // R.Ancestor v (R.base c)}

/-- Height and prescribed value of a mark. -/
def data (c : R.Index) : R.Mark c → ℝ × ℝ
  | none => (R.top c, R.tipValue q c)
  | some v => (distance G l o v.val, distance G l q v.val)

/-- Extend the distance to q by the lower envelope of the cones. -/
def potential (c : R.Index) (t : ℝ) : ℝ :=
  ⨅ i : R.Mark c, (R.data q c i).2 + |t - (R.data q c i).1|

variable [Fintype V] {x : V} {c d : R.Index} {t : ℝ}

/-- The approach along the other arm cannot save more than the
length of this one. -/
theorem to_base (c : R.Index) :
    distance G l q (R.base c) ≤ R.tipValue q c + R.armLength c := by
  rw [tipValue, ← min_add_add_right, le_min_iff]
  constructor
  · linarith only [show 0 ≤ R.armLength c from sub_nonneg.mpr (R.top_ge c)]
  · have h := R.between_bases c
    rw [R.lengths.dist_symm R.connected _ _] at h
    linarith only [h, R.lengths.triangle R.connected q (R.base (R.mate c)) (R.base c)]

theorem potential_le_mark (c : R.Index) (t : ℝ) (i : R.Mark c) :
    R.potential q c t ≤ (R.data q c i).2 + |t - (R.data q c i).1| :=
  Finite.ciInf_le (fun j => (R.data q c j).2 + |t - (R.data q c j).1|) i

theorem potential_le_ancestor (h : R.Ancestor x (R.base c)) (t : ℝ) :
    R.potential q c t ≤ distance G l q x + |t - distance G l o x| :=
  R.potential_le_mark q c t (some ⟨x, h⟩)

/-- Each vertical segment costs at least the increase of the
potential. Interchanging the endpoints bounds its decrease too. -/
theorem vertical (c : R.Index) (s t : ℝ) :
    R.potential q c t - R.potential q c s ≤ |t - s| := by
  rw [sub_le_comm]
  apply le_ciInf
  intro i
  linarith only [R.potential_le_mark q c t i, abs_sub_le t s (R.data q c i).1]

/-- At the tip, its own prescribed value is attained. -/
theorem at_top (c : R.Index) : R.potential q c (R.top c) = R.tipValue q c := by
  refine le_antisymm ?_ ?_
  · simpa [data] using R.potential_le_mark q c (R.top c) none
  apply le_ciInf
  rintro (_ | ⟨v, hv⟩)
  · simp [data]
  · simp only [data]
    unfold tipValue
    apply (min_le_left _ _).trans
    unfold armLength
    linarith only [R.ancestor_dist hv, R.lengths.triangle R.connected q v (R.base c),
      le_abs_self (R.top c - distance G l o v)]

/-- The same value is read from the two incident arms. -/
theorem tip_switch (c : R.Index) :
    R.potential q c (R.top c) = R.potential q (R.mate c) (R.top c) := by
  calc
    _ = R.tipValue q c := R.at_top q c
    _ = R.potential q (R.mate c) (R.top (R.mate c)) := by rw [R.at_top, R.tipValue_mate]
    _ = _ := by rw [R.top_mate]

/-- On a common prefix, a cone from the second column either also
occurs in the first or is bounded below by the cone from x. -/
theorem prefix_le (hc : R.Ancestor x (R.base c)) (hd : R.Ancestor x (R.base d))
    (ht : t ≤ distance G l o x) :
    R.potential q c t ≤ R.potential q d t := by
  have h := R.potential_le_ancestor q hc t
  rw [abs_of_nonpos (sub_nonpos.mpr ht)] at h
  apply le_ciInf
  rintro (_ | ⟨v, hv⟩)
  · simp only [data]
    have b := R.to_base q d
    unfold armLength at b
    have tri := R.lengths.triangle R.connected q (R.base d) x
    rw [R.lengths.dist_symm R.connected (R.base d) x] at tri
    linarith only [h, b, tri, R.ancestor_dist hd, neg_le_abs (t - R.top d)]
  · simp only [data]
    rcases R.comparable hv hd with before | after
    · exact R.potential_le_ancestor q (R.trans before hc) t
    · have tri := R.lengths.triangle R.connected q v x
      rw [R.lengths.dist_symm R.connected v x] at tri
      linarith only [h, tri, R.ancestor_dist after, neg_le_abs (t - distance G l o v)]

/-- Common-prefix switches cost zero for every potential. -/
theorem prefix_switch (hc : R.Ancestor x (R.base c)) (hd : R.Ancestor x (R.base d))
    (ht : t ≤ distance G l o x) :
    R.potential q c t = R.potential q d t :=
  le_antisymm (R.prefix_le q hc hd ht) (R.prefix_le q hd hc ht)

/-- At an original vertex the extension agrees with the graph
distance, including at the root and at a length-zero arm. -/
theorem at_vertex (v : V) :
    R.potential q (.inl v) (distance G l o v) = distance G l q v := by
  change R.potential q (.inl v) (R.top (.inl v)) = _
  rw [R.at_top]
  simp [tipValue, armLength, top, base, mate]

#print axioms tipValue_mate
#print axioms to_base
#print axioms potential_le_mark
#print axioms potential_le_ancestor
#print axioms vertical
#print axioms at_top
#print axioms tip_switch
#print axioms prefix_le
#print axioms prefix_switch
#print axioms at_vertex

end GNRS.Column.Root
