import Proofs.Combinatorics.GNRSTrace

/-!
# Parametrizing concatenations of oriented segments

A walk built from parametrized segments has a continuous parametrization
on its entire time interval. For a subinterval meeting both pieces of a
concatenation, cut the first piece at its starting time and the second at
its ending time. The intervening suffix and prefix meet at the join.
-/

noncomputable section

namespace GNRS.Trace

open Set MeasureTheory

variable {X : Type*} [MetricSpace X] {E : Data X → Prop} {p q s : Data X}
  {P Q J : ℝ → X}

/-- Rebracketing the same walk leaves all three integral functionals unchanged. -/
private lemma Data.join_assoc (a b c : Data X) :
    (a.join b).join c = a.join (b.join c) := by
  simp only [Data.join, add_assoc]

/-- A subwalk in the first piece has the entire second piece after it. -/
private lemma Sub.append (hs : Sub E s p) (hq : Valid E q) (he : p.dst = q.src) :
    Sub E s (p.join q) := by
  obtain ⟨l, r, hl, hr, hls, hsr, rfl⟩ := hs
  exact ⟨l, r.join q, hl, hr.join hq he, hls, hsr, Data.join_assoc _ _ _⟩

/-- A subwalk in the second piece has the entire first piece before it. -/
private lemma Sub.prepend (hs : Sub E s q) (hp : Valid E p) (he : p.dst = q.src) :
    Sub E s (p.join q) := by
  obtain ⟨l, r, hl, hr, hls, hsr, rfl⟩ := hs
  refine ⟨p.join l, r, hp.join hl he, hr, hls, hsr, ?_⟩
  simp only [Data.join_assoc]

/-- The pieces agree at the common endpoint. Glue their restrictions on
closed intervals after putting the second piece on the global clock. -/
private lemma join_cont (hP : Runs E p P) (hQ : Runs E q Q)
    (hL : ∀ t ≤ p.len, J t = P t) (hR : ∀ t ≥ p.len, J t = Q (t - p.len)) :
    ContinuousOn J (Icc 0 (p.len + q.len)) := by
  rw [← Icc_union_Icc_eq_Icc hP.nonneg (le_add_of_nonneg_right hQ.nonneg)]
  refine ContinuousOn.union_of_isClosed (hP.cont.congr fun t ht => hL t ht.2) ?_
    isClosed_Icc isClosed_Icc
  have hshift : MapsTo (fun t => t - p.len) (Icc p.len (p.len + q.len)) (Icc 0 q.len) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  exact (hQ.cont.comp' (continuous_id.sub continuous_const).continuousOn hshift).congr
    fun t ht => hR t ht.1

/-- Split the integral at the joining time, then translate the second
integral back to its own clock. Endpoints have Lebesgue measure zero. -/
private lemma join_ds (hP : Runs E p P) (hQ : Runs E q Q)
    (hL : ∀ t ≤ p.len, J t = P t) (hR : ∀ t ≥ p.len, J t = Q (t - p.len))
    (f : C(X, ℝ)) :
    (p.join q).ds f = ∫ t in Icc 0 (p.len + q.len), f (J t) := by
  have hle : p.len ≤ p.len + q.len := le_add_of_nonneg_right hQ.nonneg
  have hc : ContinuousOn (fun t => f (J t)) (Icc 0 (p.len + q.len)) :=
    f.continuous.comp_continuousOn (join_cont hP hQ hL hR)
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hP.nonneg
    (hc.mono (Icc_subset_Icc_right hle))
  have hj := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hle
    (hc.mono (Icc_subset_Icc_left hP.nonneg))
  change p.ds f + q.ds f = _
  rw [hP.ds, hQ.ds]
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hP.nonneg, ← intervalIntegral.integral_of_le hQ.nonneg,
    ← intervalIntegral.integral_of_le (hP.nonneg.trans hle),
    ← intervalIntegral.integral_add_adjacent_intervals hi hj]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hP.nonneg]
    exact fun t ht => congrArg f (hL t ht.2).symm
  · calc
      _ = ∫ t in p.len..p.len + q.len, f (Q (t - p.len)) := by
        rw [intervalIntegral.integral_comp_sub_right (fun t => f (Q t)) p.len,
          sub_self, add_sub_cancel_left]
      _ = _ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hle]
        exact fun t ht => congrArg f (hR t ht.1).symm

/-- Exact cuts, including the prefix length, allow another concatenation
at the next induction step. Append or prepend the unused piece intact. -/
private lemma join_split (hp : Valid E p) (hq : Valid E q) (he : p.dst = q.src)
    (hP : Runs E p P) (hQ : Runs E q Q)
    (hL : ∀ t ≤ p.len, J t = P t) (hR : ∀ t ≥ p.len, J t = Q (t - p.len))
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ p.len + q.len) :
    ∃ l r : Data X, Valid E l ∧ Valid E r ∧ l.dst = J x ∧ r.src = J x ∧
      l.len = x ∧ p.join q = l.join r := by
  rcases le_total x p.len with ht | ht
  · obtain ⟨l, r, hl, hr, hld, hrs, hlen, hcut⟩ := hP.split x hx ht
    rw [hL x ht]
    have hrq : r.dst = q.src := by rw [hcut] at he; exact he
    exact ⟨l, r.join q, hl, hr.join hq hrq, hld, hrs, hlen, by rw [hcut, Data.join_assoc]⟩
  · obtain ⟨l, r, hl, hr, hld, hrs, hlen, hcut⟩ :=
      hQ.split _ (sub_nonneg.mpr ht) (sub_le_iff_le_add'.mpr hx')
    rw [hR x ht]
    have hpl : p.dst = l.src := by rw [hcut] at he; exact he
    refine ⟨p.join l, r, hp.join hl hpl, hr, hld, hrs, ?_, by rw [hcut, Data.join_assoc]⟩
    change p.len + l.len = x
    rw [hlen, add_sub_cancel]

/-- Subintervals wholly on one side retain their original witnesses.
For a crossing, the two exact cuts give the correct duration even if an
endpoint is visited several times. -/
private lemma join_sub (hp : Valid E p) (hq : Valid E q) (he : p.dst = q.src)
    (hP : Runs E p P) (hQ : Runs E q Q)
    (hL : ∀ t ≤ p.len, J t = P t) (hR : ∀ t ≥ p.len, J t = Q (t - p.len))
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p.len + q.len) :
    ∃ s : Data X, Valid E s ∧ Sub E s (p.join q) ∧ s.len = y - x ∧
      s.src = J x ∧ s.dst = J y := by
  rcases le_total y p.len with hyt | hty
  · obtain ⟨s, hs, hsub, hlen, hsrc, hdst⟩ := hP.sub x y hx hxy hyt
    rw [hL x (hxy.trans hyt), hL y hyt]
    exact ⟨s, hs, hsub.append hq he, hlen, hsrc, hdst⟩
  rw [hR y hty]
  have hy' : y - p.len ≤ q.len := sub_le_iff_le_add'.mpr hy
  rcases le_total p.len x with htx | hxt
  · obtain ⟨s, hs, hsub, hlen, hsrc, hdst⟩ := hQ.sub _ _ (sub_nonneg.mpr htx)
      (sub_le_sub hxy le_rfl) hy'
    rw [hR x htx]
    exact ⟨s, hs, hsub.prepend hp he, by rw [hlen, sub_sub_sub_cancel_right], hsrc, hdst⟩
  -- Cut p = l a and q = b r. The desired walk is a b.
  rw [hL x hxt]
  obtain ⟨l, a, hl, ha, hld, has, hlen, hpa⟩ := hP.split x hx hxt
  obtain ⟨b, r, hb, hr, hbd, hrs, hblen, hbr⟩ := hQ.split _ (sub_nonneg.mpr hty) hy'
  have hab : a.dst = b.src := by rw [hpa, hbr] at he; exact he
  refine ⟨a.join b, ha.join hb hab, ?_, ?_, has, hbd⟩
  · refine ⟨l, r, hl, hr, hld.trans has.symm, hbd.trans hrs.symm, ?_⟩
    rw [hpa, hbr]
    simp only [Data.join_assoc]
  · have hsum : p.len = l.len + a.len := congrArg Data.len hpa
    change a.len + b.len = y - x
    linarith only [hsum, hlen, hblen]

/-- The global clock changes pieces at the first duration. At that
instant either formula gives the same point, even for duration zero. -/
private lemma runs_join (hp : Valid E p) (hq : Valid E q) (he : p.dst = q.src)
    (hP : Runs E p P) (hQ : Runs E q Q) : ∃ J, Runs E (p.join q) J := by
  let J := fun t => if t ≤ p.len then P t else Q (t - p.len)
  have hL (t : ℝ) (ht : t ≤ p.len) : J t = P t := ite_eq_left ht
  have hR (t : ℝ) (ht : p.len ≤ t) : J t = Q (t - p.len) := by
    rcases ht.eq_or_lt with rfl | hlt
    · rw [hL _ le_rfl, sub_self, hP.right, hQ.left, he]
    · exact ite_eq_right hlt.not_ge
  refine ⟨J, add_nonneg hP.nonneg hQ.nonneg, (hL _ hP.nonneg).trans hP.left,
    ?_, join_cont hP hQ hL hR, join_sub hp hq he hP hQ hL hR, join_ds hP hQ hL hR,
    join_split hp hq he hP hQ hL hR⟩
  change J (p.len + q.len) = q.dst
  rw [hR _ (le_add_of_nonneg_right hQ.nonneg), add_sub_cancel_left, hQ.right]

/-- At a stop the only time is zero. Each piece of any cut is this
same stop, and integration over the singleton gives zero. -/
private lemma runs_stop (x : X) : Runs E (Data.stop x) (fun _ => x) := by
  have hstop : (Data.stop x).join (Data.stop x) = Data.stop x := by
    simp [Data.join, Data.stop]
  refine ⟨le_refl _, rfl, rfl, continuousOn_const, ?_, ?_, ?_⟩
  · intro a b ha hab hb
    change b ≤ 0 at hb
    refine ⟨Data.stop x, .stop x, ⟨Data.stop x, Data.stop x, .stop x, .stop x,
      rfl, rfl, by rw [hstop, hstop]⟩, ?_, rfl, rfl⟩
    exact (sub_eq_zero.mpr (le_antisymm (hb.trans ha) hab)).symm
  · intro f
    simp [Data.stop]
  · intro a ha ha'
    exact ⟨Data.stop x, Data.stop x, .stop x, .stop x, rfl, rfl,
      le_antisymm ha ha', hstop.symm⟩

/-- Parametrizations of all allowed segments extend to every finite
valid walk, keeping exact cuts, subwalks and the arclength integral. -/
theorem Valid.runs (hp : Valid E p) (h : ∀ p, E p → ∃ Q, Runs E p Q) :
    ∃ Q, Runs E p Q := by
  induction hp with
  | stop x => exact ⟨_, runs_stop x⟩
  | step hs => exact h _ hs
  | join hp hq he ihp ihq =>
    obtain ⟨_, hP⟩ := ihp
    obtain ⟨_, hQ⟩ := ihq
    exact runs_join hp hq he hP hQ

#print axioms Data.join_assoc
#print axioms Sub.append
#print axioms Sub.prepend
#print axioms join_cont
#print axioms join_ds
#print axioms join_split
#print axioms join_sub
#print axioms runs_join
#print axioms runs_stop
#print axioms Valid.runs

end GNRS.Trace
