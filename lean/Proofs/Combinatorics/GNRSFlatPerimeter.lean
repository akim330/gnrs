import Proofs.Combinatorics.GNRSFlatRim

/-!
# Connectivity and supports of the perimeter branches

For disjointness it suffices to use the ordinary coordinates of
the mesh cells. A branch on a given ring uses only its boundary
coordinates. On the top side the last branch can extend to both
outside intervals, leaving all the other allotted intervals free.
-/

namespace GNRS.Flat.Spokes
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {w h m n x y : ℕ}
  {M : Mesh G w h} {D : Set V} {g : Fin m → V} (A : Spokes M D g x y n)

/-- The last branch joins five straight segments at four corners. -/
theorem back_conn (i : Fin n) : (G.induce (A.back i)).Connected := by
  have := A.cols i A.first
  have := A.cols i A.last
  have := A.rows i
  have rw : A.r i < w := by omega
  have lw : A.l i < w := by omega
  have th : A.t i < h := by omega
  have bh : A.b i < h := by omega
  obtain ⟨u,hu⟩ := Disc.inhabited (M.conn rw th)
  obtain ⟨v,hv⟩ := Disc.inhabited (M.conn rw bh)
  obtain ⟨z,hz⟩ := Disc.inhabited (M.conn lw bh)
  obtain ⟨a,ha⟩ := Disc.inhabited (M.conn lw th)
  unfold back
  refine induce_union_connected ?_ (M.rect_conn (by omega) (by omega) le_rfl th).preconnected
    ⟨a,.inr (M.sub_rect le_rfl le_rfl le_rfl (by omega) ha),
      M.sub_rect le_rfl (by omega) le_rfl le_rfl ha⟩
  refine Connected.preconnected (induce_union_connected ?_
    (M.rect_conn le_rfl lw (by omega) bh).preconnected
    ⟨z,.inr (M.sub_rect le_rfl (by omega) le_rfl le_rfl hz),
      M.sub_rect le_rfl le_rfl (by omega) le_rfl hz⟩)
  refine Connected.preconnected (induce_union_connected ?_
    (M.rect_conn (by omega) rw le_rfl bh).preconnected
    ⟨v,.inr (M.sub_rect le_rfl le_rfl (by omega) le_rfl hv),
      M.sub_rect (by omega) le_rfl le_rfl le_rfl hv⟩)
  exact Connected.preconnected (induce_union_connected
    (M.rect_conn (by omega) rw le_rfl th).preconnected
    (M.rect_conn le_rfl rw (by omega) bh).preconnected
    ⟨u,M.sub_rect (by omega) le_rfl le_rfl le_rfl hu,
      M.sub_rect le_rfl le_rfl le_rfl (by omega) hu⟩)

theorem rim_conn (i j : Fin n) : (G.induce (A.rim i j)).Connected := by
  by_cases hj : j = A.last
  · rw [rim,ite_eq_left hj]
    exact A.back_conn _
  rw [rim,ite_eq_right hj]
  have := A.rows i
  have := A.cols i A.last
  have := A.limit j
  exact M.rect_conn (A.reaches j) (by omega) le_rfl (by omega)

/-- Coordinate restrictions independent of how a vertex of the branch
is reached. The final two implications characterize the allotted
part of the top row. -/
structure On (i j : Fin n) (u v : ℕ) : Prop where
  xlo : A.l i ≤ u
  xhi : u ≤ A.r i
  ylo : A.t i ≤ v
  yhi : v ≤ A.b i
  edge : u = A.l i ∨ u = A.r i ∨ v = A.t i ∨ v = A.b i
  line : j ≠ A.last → A.col j ≤ u ∧ u ≤ A.stop j ∧ v = A.t i
  closing : j = A.last → u < A.col A.first ∨ A.col A.last ≤ u ∨ v = A.b i

theorem locate {i j : Fin n} {z} (hz : z ∈ A.rim i j) :
    ∃ u v, z ∈ M.cell u v ∧ A.On i j u v := by
  have := A.cols i A.first
  have := A.cols i A.last
  have := A.rows i
  by_cases eq : j = A.last
  · subst j
    rw [rim,ite_eq_left rfl] at hz
    rcases hz with (((⟨u,v,a,b,c,d,h⟩ | ⟨u,v,a,b,c,d,h⟩) | ⟨u,v,a,b,c,d,h⟩) |
      ⟨u,v,a,b,c,d,h⟩) | ⟨u,v,a,b,c,d,h⟩
    all_goals
      exact ⟨u,v,h,by omega,by omega,by omega,by omega,by omega,
        fun ne => (ne rfl).elim,fun _ => by omega⟩
  rw [rim,ite_eq_right eq] at hz
  obtain ⟨u,v,a,b,c,d,h⟩ := hz
  have := A.limit j
  have := A.extremes j
  exact ⟨u,v,h,by omega,by omega,by omega,by omega,by omega,
    fun _ => ⟨a,b,by omega⟩,fun e => (eq e).elim⟩

theorem rim_inside (i j : Fin n) : A.rim i j ⊆ D \ range g := by
  intro z hz
  obtain ⟨u,v,h,a,b,c,d,_⟩ := A.locate hz
  have := A.rows i
  have := A.cols i j
  exact A.safe (M.sub_rect (by omega) (by omega) (by omega) (by omega) h)

variable {A} {i j k m' : Fin n} {u v : ℕ}

theorem On.valid (loc : A.On i j u v) : u < w ∧ v < h := by
  have := A.cols i j
  have := A.rows i
  have := loc.xhi
  have := loc.yhi
  omega

/-- A deeper rectangle lies strictly beyond each side of the
preceding one. -/
private theorem On.layers (loc : A.On i j u v) (other : A.On k m' u v)
    (lt : i < k) : False := by
  have := other.xlo
  have := other.xhi
  have := other.ylo
  have := other.yhi
  have := loc.edge
  have := A.cols k m'
  have := A.rows k
  unfold l r t b at *
  omega

/-- On a single perimeter, no two distinct columns use the same
portion of the top edge. -/
private theorem On.intervals (loc : A.On i j u v) (other : A.On i k u v)
    (lt : j < k) : False := by
  have start := A.before lt
  have diff : j ≠ A.last := by
    have : A.last.val = n-1 := rfl
    omega
  obtain ⟨a,b,c⟩ := loc.line diff
  by_cases eq : k = A.last
  · subst k
    have := A.extremes j
    have := A.rows i
    have := other.closing rfl
    omega
  exact start.not_ge ((other.line eq).1.trans b)

theorem On.unique (loc : A.On i j u v) (other : A.On k m' u v) : i = k ∧ j = m' := by
  have eq : i = k := by
    by_contra ne
    exact (lt_or_gt_of_ne ne).elim (loc.layers other) (other.layers loc)
  subst k
  refine ⟨rfl,?_⟩
  by_contra ne
  exact (lt_or_gt_of_ne ne).elim (loc.intervals other) (other.intervals loc)

/-- Each chosen column meets the top edge of the outermost rim in
the branch assigned to that column. -/
theorem On.ray (loc : A.On i j (A.col k) v) (up : v ≤ y) : i = A.first ∧ j = k := by
  have eq : i = A.first := by
    have := loc.ylo
    have : A.first.val = 0 := rfl
    unfold t at *
    omega
  have h : A.t i = v := by
    have := loc.ylo
    unfold t at *
    omega
  have here : A.On i k (A.col k) v := by
    rw [← h]
    have := A.cols i k
    have := A.rows i
    exact ⟨by omega,by omega,le_rfl,by omega,.inr (.inr (.inl rfl)),
      fun _ => ⟨le_rfl,A.reaches k,rfl⟩,fun e => .inr (.inl (by rw [e]))⟩
  exact ⟨eq,(loc.unique here).2⟩

#print axioms rim_conn
#print axioms rim_inside
#print axioms On.unique
#print axioms On.ray

end GNRS.Flat.Spokes
