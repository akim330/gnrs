import Proofs.Combinatorics.GNRSBend

/-!
# Noncrossing subfamilies and the sides of a crooked transaction

The planar-or-crooked extraction is the endpoint argument of
Kawarabayashi, Thomas and Wollan, `secGM9.tex`. We use target crooked
order at least four, where the deletion lemma really does give that
exact order from a larger one. The target cannot indiscriminately be
lowered to one, since a single chord is always peripheral.

The second argument allows certain chords to be designated hot.
If no cold chord is crossed, a cold chord must contain a hot endpoint
on each side. Indeed, an inner cold chord always gives a strictly
shorter open arc to search.
-/

namespace GNRS.Bend

variable {n : ℕ} {M N : Family n} {p q : Chord n} {a b c d x y : Fin n}

/-- No member of `M` crosses this particular chord. -/
def Uncrossed (M : Family n) (p : Chord n) : Prop :=
  ∀ a ∈ p, ∀ b ∈ p, ∀ q ∈ M, ∀ x ∈ q, ∀ y ∈ q, Between a x b → ¬ Between b y a

/-- The endpoint condition for a planar transaction. -/
def Planar (M : Family n) : Prop := ∀ p ∈ M, Uncrossed M p

theorem Between.cross (h : Between a x b) (k : Between b y a) :
    Between x b y ∧ Between y a x := by
  unfold Between at *
  omega

theorem Transaction.mono (h : Transaction M) (sub : N ⊆ M) : Transaction N := by
  obtain ⟨s,t,banks⟩ := h
  exact ⟨s,t,banks.mono sub⟩

theorem Planar.mono (h : Planar M) (sub : N ⊆ M) : Planar N :=
  fun p hp a ha b hb q hq => h p (sub hp) a ha b hb q (sub hq)

/-- A peripheral member cannot be crossed. -/
theorem Gap.uncrossed (gap : Gap M a b) (hm : Matching M) (hp : p ∈ M)
    (ha : a ∈ p) (hb : b ∈ p) (ne : a ≠ b) : Uncrossed M p := by
  intro c hc d hd q hq x hx y hy cxd dyc
  rw [hm.pair hp ha hb ne] at hc hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact cxd.distinct.2.2 rfl
  · exact gap x ⟨q,hq,hx⟩ cxd
  · exact gap y ⟨q,hq,hy⟩ dyc
  exact cxd.distinct.2.2 rfl

/-- Add back an uncrossed member after extracting a planar family. -/
theorem Planar.restore (h : Planar N) (sub : N ⊆ M) (hp : p ∈ M)
    (free : Uncrossed M p) : Planar (insert p N) := by
  intro q hq a ha b hb r hr x hx y hy axb bya
  have inc : insert p N ⊆ M := Finset.insert_subset hp sub
  rcases Finset.mem_insert.mp hq with rfl | hqN
  · exact free a ha b hb r (inc hr) x hx y hy axb bya
  rcases Finset.mem_insert.mp hr with rfl | hr
  · have alt := axb.cross bya
    exact free x hx y hy q (sub hqN) b hb a ha alt.1 alt.2
  exact h q hqN a ha b hb r hr x hx y hy axb bya

/-- A singleton matching has no crossing. -/
theorem Matching.singleton_planar (h : Matching M) (hp : p ∈ M) :
    Planar {p} := by
  intro q hq a ha b hb r hr x hx y _ axb _
  rw [Finset.mem_singleton] at hq hr
  subst q r
  rw [h.pair hp ha hb axb.distinct.2.2] at hx
  simp [axb.distinct.1.symm,axb.distinct.2.1] at hx

/-- Repeated deletion reaches any prescribed order at least four. -/
theorem Crooked.thin (h : Crooked M) {k : ℕ} (hk : 4 ≤ k) (size : k ≤ M.card) :
    ∃ N ⊆ M, N.card = k ∧ Crooked N := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases eq : M.card = k
    · exact ⟨M,Finset.Subset.refl _,eq,h⟩
    obtain ⟨p,hp,good⟩ := h.erase (by omega)
    have count := Finset.card_erase_add_one hp
    obtain ⟨N,sub,card,crook⟩ := ih _ (Finset.erase_ssubset hp) good (by omega)
    exact ⟨N,Finset.Subset.trans sub (Finset.erase_subset _ _),card,crook⟩

/-- Obtain the requested noncrossing or crooked subfamily at the
KTW threshold. Subfamilies inherit the original transaction cuts. -/
theorem planar_or_crooked (hm : Matching M) (tr : Transaction M)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 4 ≤ q) (size : p + q - 2 ≤ M.card) :
    (∃ N ⊆ M, N.card = p ∧ Planar N) ∨ (∃ N ⊆ M, N.card = q ∧ Crooked N) := by
  induction M using Finset.strongInductionOn generalizing p with
  | _ M ih =>
    by_cases one : p = 1
    · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
      exact .inl ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp [one],hm.singleton_planar hx⟩
    by_cases clean : NoPeripheral M
    · exact .inr ((show Crooked M from ⟨hm,tr,clean⟩).thin hq (by omega))
    have ex : ∃ x ∈ M, Uncrossed M x := by
      by_contra miss
      apply clean
      intro x hx a ha b hb ne
      by_contra empty
      have gap : Gap M a b := fun z hz azb => empty ⟨z,hz,azb⟩
      exact miss ⟨x,hx,gap.uncrossed hm hx ha hb ne⟩
    obtain ⟨x,hx,free⟩ := ex
    have sub := Finset.erase_subset x M
    have count := Finset.card_erase_add_one hx
    rcases ih _ (Finset.erase_ssubset hx) (hm.mono sub) (tr.mono sub)
        (p := p-1) (by omega) (by omega) with ⟨N,Nsub,Ncard,flat⟩ | ⟨N,Nsub,Ncard,good⟩
    · have out : x ∉ N := fun h => Finset.notMem_erase _ _ (Nsub h)
      have inc := Finset.Subset.trans Nsub sub
      refine .inl ⟨insert x N,Finset.insert_subset hx inc,?_,flat.restore inc hx free⟩
      rw [Finset.card_insert_of_notMem out]
      omega
    exact .inr ⟨N,Finset.Subset.trans Nsub sub,Ncard,good⟩

#print axioms Crooked.thin
#print axioms planar_or_crooked

section Hot

/-- Number of unit rim steps in the clockwise arc. For equal positions
we take the full circuit, though only distinct ends are needed below. -/
def span (a b : Fin n) : ℕ :=
  if a < b then b.val - a.val else n + b.val - a.val

theorem Between.shorter (h : Between a x b) : span a x < span a b ∧ span x b < span a b := by
  unfold Between at h
  unfold span
  split_ifs <;> omega

theorem Between.of_not_reverse (ab : a ≠ b) (ax : a ≠ x) (xb : x ≠ b)
    (out : ¬ Between b x a) : Between a x b := by
  unfold Between at *
  omega

variable {Hot : Chord n → Prop}

/-- This side of a cold chord has no hot endpoints. -/
def ColdSide (M : Family n) (Hot : Chord n → Prop) (a b : Fin n) : Prop :=
  ∀ q ∈ M, Hot q → ∀ x ∈ q, ¬ Between a x b

/-- Any cold chord has a hot endpoint strictly on the indicated side.
An intervening cold chord must be entirely on that side, so it gives
a smaller instance with the same global set of marks. -/
theorem Crooked.hot_inside (h : Crooked M)
    (uncrossed : ∀ q ∈ M, ¬Hot q → Uncrossed M q)
    {p : Chord n} (hp : p ∈ M) (cold : ¬Hot p) {a b : Fin n} (ha : a ∈ p) (hb : b ∈ p) (ne : a ≠ b) :
    ∃ q ∈ M, Hot q ∧ ∃ x ∈ q, Between a x b := by
  obtain ⟨x,⟨q,hq,hx⟩,axb⟩ := h.nonperipheral p hp a ha b hb ne
  by_cases hot : Hot q
  · exact ⟨q,hq,hot,x,hx,axb⟩
  obtain ⟨y,hy,xy⟩ := h.toMatching.other hq hx
  have qp : q ≠ p := by
    intro e
    have xp := e ▸ hx
    rw [h.toMatching.pair hp ha hb ne] at xp
    simp [axb.distinct.1.symm,axb.distinct.2.1] at xp
  have ay : a ≠ y := fun e => qp (h.unique hq hp hy (e ▸ ha))
  have yb : y ≠ b := fun e => qp (h.unique hq hp hy (e.symm ▸ hb))
  have ayb := Between.of_not_reverse ne ay yb (uncrossed p hp cold a ha b hb q hq x hx y hy axb)
  rcases axb.part ayb xy.symm with ayx | xyb
  · obtain ⟨r,hr,hotr,z,hz,yzx⟩ :=
      Crooked.hot_inside h uncrossed hq hot hy hx xy.symm
    exact ⟨r,hr,hotr,z,hz,axb.left (ayx.right yzx)⟩
  obtain ⟨r,hr,hotr,z,hz,xzy⟩ := Crooked.hot_inside h uncrossed hq hot hx hy xy
  exact ⟨r,hr,hotr,z,hz,axb.right (xyb.left xzy)⟩
termination_by span a b
decreasing_by
  · exact ayx.shorter.2.trans axb.shorter.1
  · exact xyb.shorter.1.trans axb.shorter.2

/-- If every cold chord is uncrossed and has all hot endpoints on
one side, then every chord is hot. -/
theorem Crooked.all_hot (h : Crooked M)
    (uncrossed : ∀ q ∈ M, ¬Hot q → Uncrossed M q)
    (one_side : ∀ p ∈ M, ¬Hot p → ∀ a ∈ p, ∀ b ∈ p, a ≠ b →
      ColdSide M Hot a b ∨ ColdSide M Hot b a) :
    ∀ p ∈ M, Hot p := by
  intro p hp
  by_contra cold
  obtain ⟨a,b,ne,ep⟩ := Finset.card_eq_two.mp (h.two _ hp)
  have ha : a ∈ p := by simp [ep]
  have hb : b ∈ p := by simp [ep]
  rcases one_side p hp cold a ha b hb ne with f | f
  · obtain ⟨q,hq,hot,x,hx,axb⟩ := h.hot_inside uncrossed hp cold ha hb ne
    exact f q hq hot x hx axb
  obtain ⟨q,hq,hot,x,hx,bxa⟩ := h.hot_inside uncrossed hp cold hb ha ne.symm
  exact f q hq hot x hx bxa

#print axioms Crooked.hot_inside
#print axioms Crooked.all_hot

end Hot
end GNRS.Bend
