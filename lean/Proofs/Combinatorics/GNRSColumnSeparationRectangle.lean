import Proofs.Combinatorics.GNRSColumnSeparationArc

/-!
# Excluding the zero set near two pairs of excursions

This is the rectangle argument of `ord:two-side` of the pinned
`ordered.tex`. The unit is R/1000. A boundary column in the rectangle
violates extremality. Any other point of the zero set there corresponds
to a switch across the arcs. Both pairs of short paths must then reach
its endpoints, providing a forbidden shortcut in the original metric.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Arc
open SimpleGraph Separation.Packing Separation.Ordered

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {K J : Set ℝ} {F : Arc D K}
  {u s t : ℝ} {x y : R.Index × ℝ} {i j : R.Index}

/-- The narrow-band tests on a pair, with the two excursions at each
endpoint. The gap 5000u is already enough for this argument. -/
structure Test (F : Arc D K) (J : Set ℝ) (u : ℝ) (x y : R.Index × ℝ) : Prop where
  pos : 0 < u
  sub : J ⊆ K
  thin : ∀ h ∈ J, |h-x.2| ≤ u/1000
  gap : 5000*u < D.links.metric x y
  close : |F.field y.1 y.2 - F.field x.1 x.2| ≤ u
  first : F.Rays J u x
  second : F.Rays J u y

lemma Rays.start (p : F.Rays J u x) : x.2 ∈ J := by
  obtain ⟨_,_,_,path,_⟩ := p.low
  exact path.back.finish

namespace Test
variable (T : F.Test J u x y)
include T

lemma left :
    Excursion (D.coded F.a J) (F.profile u (F.field x.1 x.2) x.2)
      (D.short F.a J u x) (D.code F.a x.1) :=
  T.first.excursion T.pos T.sub T.thin T.first.start (by simpa using T.pos.le)

lemma right :
    Excursion (D.coded F.a J) (F.profile u (F.field x.1 x.2) x.2)
      (D.short F.a J u y) (D.code F.a y.1) :=
  T.second.excursion T.pos T.sub T.thin T.first.start T.close

/-- A switch close in height cannot connect any two visited columns
of the respective short paths. The shortcut is an actual route. -/
lemma far (hx : D.short F.a J u x (D.code F.a i))
    (hy : D.short F.a J u y (D.code F.a j)) (sw : D.links.Switch i j t)
    (height : |t-x.2| ≤ 20*u) : False := by
  obtain ⟨s,a,p,lo⟩ := short.witness hx
  obtain ⟨v,b,q,hi⟩ := short.witness hy
  have route := ((((p.route.chain (.line _ _ t)).chain (.switch sw)).chain
    (.line _ _ v)).chain q.back.route)
  have small := D.links.metric_le (p := x) (q := y) route
  have ht := abs_sub_le t x.2 s
  have hv := abs_sub_le v x.2 t
  rw [abs_sub_comm x.2] at ht hv
  linarith only [T.gap,T.pos,lo,hi,height,small,ht,hv,T.thin s p.finish,T.thin v q.finish]

/-- Visiting a common column is already impossible. -/
lemma apart (n : ℕ) (hx : D.short F.a J u x n) (hy : D.short F.a J u y n) : False := by
  obtain ⟨i,s,a,rfl,p,lo⟩ := hx
  obtain ⟨t,b,q,hi⟩ := short.witness hy
  have route := (p.route.chain (.line _ _ t)).chain q.back.route
  have small := D.links.metric_le (p := x) (q := y) route
  have ht := abs_sub_le t x.2 s
  rw [abs_sub_comm x.2] at ht
  linarith only [T.gap,T.pos,lo,hi,small,ht,T.thin s p.finish,T.thin t q.finish]

/-- The finite strip traversal forces the two center ranks onto
different sides. Their boundary status will be excluded separately. -/
theorem opposite :
    side F.peak (D.code F.a x.1) ≠ side F.peak (D.code F.a y.1) := by
  have nc := D.coded_order F.a Set.univ
  have symm := fun n m (e : D.coded F.a J n m) => D.coded_symm F.a e
  have links := fun n m (e : D.coded F.a J n m) => D.coded_any F.a e
  have far' : ∀ n m, D.short F.a J u x n → D.short F.a J u y m → ¬ D.coded F.a J n m := by
    rintro _ _ hx hy ⟨i,j,rfl,rfl,t,ht,sw⟩
    exact T.far hx hy sw (by linarith only [T.thin t ht,T.pos])
  have strip := strip_of_profiles (peak := F.peak) nc symm links T.apart far' T.left T.right
    (by
      rintro _ _ ⟨i,j,rfl,rfl,t,ht,sw⟩
      refine ⟨_,F.monotone T.pos (T.sub ht) (F.field x.1 x.2),fun n => ?_,?_⟩
      · refine (F.transfer T.pos (T.sub T.first.start) (T.sub ht) _ n).trans ?_
        rw [div_le_iff₀ T.pos,abs_sub_comm]
        linarith only [T.thin t ht,T.pos]
      · rw [profile_code,profile_code,F.agree i j t (T.sub ht) sw])
  exact strip.opposite nc links (F.monotone T.pos (T.sub T.first.start) _)
    T.apart T.left T.right

/-- At any height within the rectangle all normalized profile values
have changed by at most 80 units. -/
lemma shift (ht : t ∈ K) (height : |t-x.2| ≤ 20*u) (n : ℕ) :
    |F.profile u (F.field x.1 x.2) x.2 n - F.profile u (F.field x.1 x.2) t n| ≤ 80 := by
  refine (F.transfer T.pos (T.sub T.first.start) ht _ n).trans ?_
  rw [div_le_iff₀ T.pos,abs_sub_comm]
  linarith only [height]

/-- The low and high terminal values straddle every profile value in
the rectangle. Such a value cannot be at the bottom or at the peak. -/
lemma interior (ht : t ∈ K) (height : |t-x.2| ≤ 20*u)
    (near : |F.field i t - F.field x.1 x.2| ≤ 200*u) :
    F.transverse.side i = some (side F.peak (D.code F.a i)) := by
  let f := F.profile u (F.field x.1 x.2) t
  have profile : Profile F.peak f := F.monotone T.pos ht _
  have at_i : |f (D.code F.a i)| ≤ 200 := by
    unfold f
    rw [profile_code,abs_div,abs_of_pos T.pos,div_le_iff₀ T.pos]
    exact near
  have open_arc : ¬ (i = F.a ∨ i = F.b) := by
    rcases T.left.low with ⟨n,_,low⟩
    rcases T.left.high with ⟨m,_,high⟩
    obtain ⟨l,h⟩ := abs_le.mp at_i
    rintro (rfl|rfl)
    · rw [D.code_zero] at l
      have e := (abs_le.mp (T.shift ht height n)).1
      change _ ≤ _ - f n at e
      linarith only [l,low,e,profile.root n]
    · have upper : f m ≤ f F.peak := by
        rcases le_total m F.peak with a | a
        · exact profile.up _ _ a le_rfl
        · exact profile.down _ _ le_rfl a
      change f F.peak ≤ 200 at h
      have e := (abs_le.mp (T.shift ht height m)).2
      change _ - f m ≤ _ at e
      linarith only [h,high,e,upper]
  exact ite_eq_right open_arc

/-- Both short words must encounter a link joining the two arcs near
the reference value. Any pair of such encounters yields either a
common column or a forbidden shortcut through the link. -/
lemma no_cross (ht : t ∈ K) (height : |t-x.2| ≤ 20*u)
    (near : |F.field i t - F.field x.1 x.2| ≤ 200*u)
    (sw : D.links.Switch i j t) (lo : D.code F.a i < F.peak) (hi : F.peak ≤ D.code F.a j) :
    False := by
  have nc := D.coded_order F.a Set.univ
  have links := fun n m (e : D.coded F.a J n m) => D.coded_any F.a e
  have profile := F.monotone T.pos ht (F.field x.1 x.2)
  have edge := D.coded_switch F.a sw
  let f := F.profile u (F.field x.1 x.2) t
  have equal : f (D.code F.a i) = f (D.code F.a j) := by
    unfold f
    rw [profile_code,profile_code,F.agree _ _ t ht sw]
  have small : |f (D.code F.a i)| ≤ 200 := by
    unfold f
    rw [profile_code,abs_div,abs_of_pos T.pos,div_le_iff₀ T.pos]
    exact near
  have left := encounter nc links T.left profile (T.shift ht height) edge lo hi equal small
  have right := encounter nc links T.right profile (T.shift ht height) edge lo hi equal small
  rcases left with a | a <;> rcases right with b | b
  · exact T.apart _ a b
  · exact T.far a b sw height
  · exact T.far a b (D.links.reverse_switch sw) height
  · exact T.apart _ a b

/-- The transverse zero set misses the whole closed rectangle. -/
theorem rectangle {v : ℝ} (height : |t-x.2| ≤ 20*u)
    (near : |v-F.field x.1 x.2| ≤ 200*u) : (v,t) ∉ F.transverse.zeroSet := by
  rintro ⟨i,h,ht,eq,hz⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  change |F.field i t - F.field x.1 x.2| ≤ 200*u at near
  have on_i := T.interior ht height near
  rcases hz with h | ⟨j,sw,ne⟩
  · rw [on_i] at h
    contradiction
  have near_j := near
  rw [F.agree i j _ ht sw] at near_j
  rw [on_i,T.interior ht height near_j] at ne
  simp only [ne_eq,Option.some.injEq,side,decide_eq_decide] at ne
  rcases lt_or_ge (D.code F.a i) F.peak with l | r
  · exact T.no_cross ht height near sw l (le_of_not_gt fun h => ne (iff_of_true l h))
  · exact T.no_cross ht height near_j (D.links.reverse_switch sw)
      (lt_of_not_ge fun k => ne (iff_of_false r.not_gt k.not_gt)) r

#print axioms Rays.start
#print axioms left
#print axioms right
#print axioms far
#print axioms apart
#print axioms opposite
#print axioms shift
#print axioms interior
#print axioms no_cross
#print axioms rectangle

end Test
end GNRS.Column.Root.Contour.Arc
