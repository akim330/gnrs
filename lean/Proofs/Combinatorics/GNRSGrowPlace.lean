import Proofs.Combinatorics.GNRSGrowRank

/-!
# Small patterns and their placement at prescribed sites

Nested crosses and sequences of surface patterns have subfamilies of
bounded size which still contain the pattern. The marked sites of any
family can then be sent, in order from a chosen cut o, to the first
sites of a prescribed increasing list f read from the cut v. After that
the pattern is read from v itself.

For a leap the cut o is one from which its base is in nested order. For
nested crosses and surface patterns it is the cut in the definition.
-/

noncomputable section
open scoped Classical
namespace GNRS.Bend

variable {n n' k l q g κ N : ℕ} {P Q F : Family n} {o : Fin n} {v : Fin n'}

section Small

/-- The marked sites, as a finite set. -/
def marks (F : Family n) : Finset (Fin n) := Finset.univ.filter (Marked F)

theorem mem_marks {x : Fin n} : x ∈ marks F ↔ Marked F x := by simp [marks]

theorem Matching.marks_card (hm : Matching F) : (marks F).card ≤ 2 * F.card := by
  have sub : marks F ⊆ F.biUnion id := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_marks.mp hx
    exact Finset.mem_biUnion.mpr ⟨p,hp,hx⟩
  refine (Finset.card_le_card sub).trans ?_
  rw [Nat.mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun p hp => (hm.two p hp).le

/-- The 2q displayed chords are enough. The cut is unchanged. -/
theorem CrossPairs.small (A : CrossPairs F o q)
    (nest : ∀ i j, i < j → clock o (A.d j) < clock o (A.c i)) :
    ∃ F' ⊆ F, F'.card ≤ 2*q ∧ ∃ B : CrossPairs F' o q,
      ∀ i j, i < j → clock o (B.d j) < clock o (B.c i) := by
  refine ⟨A.left.family ∪ A.right.family,Finset.union_subset A.left.sub A.right.sub,?_,
    ⟨A.a,A.b,A.c,A.d,fun i => ?_,fun i => ?_,A.ab,A.cd,A.gap,A.banks⟩,nest⟩
  · refine (Finset.card_union_le _ _).trans ?_
    rw [A.left.size,A.right.size]
    omega
  · exact Finset.mem_union_left _ (A.left.mem_family.mpr ⟨i,rfl⟩)
  exact Finset.mem_union_right _ (A.right.mem_family.mpr ⟨i,rfl⟩)

theorem Nested.small (h : Nested F q) : ∃ F' ⊆ F, Nested F' q ∧ F'.card ≤ 2*q := by
  obtain ⟨o,A,nest⟩ := h
  obtain ⟨F',sub,size,B,hB⟩ := A.small nest
  exact ⟨F',sub,⟨o,B,hB⟩,size⟩

theorem small_surface (h : Crosscap F k ∨ Handle F k) :
    ∃ F' ⊆ F, (Crosscap F' k ∨ Handle F' k) ∧ F'.card ≤ 2*k := by
  rcases h with ⟨o,A,up⟩ | ⟨o,A,B,da,db,xx,xy,yy⟩
  · exact ⟨A.family,A.sub,.inl ⟨o,A.own,up⟩,by rw [A.size]; omega⟩
  refine ⟨A.family ∪ B.family,Finset.union_subset A.sub B.sub,
    .inr ⟨o,A.own.enlarge Finset.subset_union_left,B.own.enlarge Finset.subset_union_right,
      da,db,xx,xy,yy⟩,?_⟩
  refine (Finset.card_union_le _ _).trans ?_
  rw [A.size,B.size]
  omega

/-- g patterns of thickness κ need at most 2κg chords. -/
theorem Successive.small (S : Successive F o g κ) :
    ∃ F' ⊆ F, Nonempty (Successive F' o g κ) ∧ F'.card ≤ 2*κ*g := by
  choose part sub thick size using fun i => small_surface (S.thick i)
  refine ⟨Finset.univ.biUnion part,
    Finset.biUnion_subset.mpr fun i _ => (sub i).trans (S.sub i),
    ⟨⟨part,fun i => Finset.subset_biUnion_of_mem _ (Finset.mem_univ i),thick,?_⟩⟩,?_⟩
  · exact fun i j ij x y hx hy => S.before i j ij x y (hx.mono (sub i)) (hy.mono (sub j))
  refine (Finset.card_biUnion_le_card_mul _ _ _ fun i _ => size i).trans ?_
  rw [Finset.card_univ,Fintype.card_fin,Nat.mul_comm]

end Small

section Place

/-- All sites of a rim in their order from the cut v. -/
theorem exists_list (v : Fin n) : ∃ f : Fin n → Fin n, StrictMono (clock v ∘ f) := by
  let f (i : Fin n) : Fin n :=
    if h : v.val + i.val < n then ⟨v.val+i.val,h⟩ else ⟨v.val+i.val-n,by omega⟩
  have val (i) : clock v (f i) = v.val + i.val := by
    unfold clock
    by_cases h : v.val + i.val < n
    · simp only [f,dite_eq_left h,Fin.le_def]
      split_ifs <;> omega
    simp only [f,dite_eq_right h,Fin.le_def]
    split_ifs <;> omega
  refine ⟨f,fun i j ij => ?_⟩
  simp only [Function.comp_apply,val]
  omega

/-- Send the marked sites of F, in order from o, to the first sites of
the increasing list f. -/
theorem exists_rides (F : Family n) (o : Fin n) (f : Fin N → Fin n') (v : Fin n')
    (inc : StrictMono (clock v ∘ f)) (room : (marks F).card ≤ N) :
    ∃ τ, Rides F τ o v ∧ ∀ x, Marked F x → τ x ∈ Set.range f := by
  let below (x : Fin n) := (marks F).filter fun y => clock o y < clock o x
  have less {x y} (hx : Marked F x) (lt : clock o x < clock o y) :
      (below x).card < (below y).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨x,?_,?_⟩
    · intro z hz
      obtain ⟨hz,zx⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz,zx.trans lt⟩
    · exact Finset.mem_filter.mpr ⟨mem_marks.mpr hx,lt⟩
    exact fun hx => lt_irrefl _ (Finset.mem_filter.mp hx).2
  have fit {x} (hx : Marked F x) : (below x).card < N := by
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) room
    exact Finset.filter_ssubset.mpr ⟨x,mem_marks.mpr hx,lt_irrefl _⟩
  let τ (x : Fin n) : Fin n' := if h : (below x).card < N then f ⟨_,h⟩ else v
  have val {x} (hx : Marked F x) : τ x = f ⟨_,fit hx⟩ := dite_eq_left (fit hx)
  refine ⟨τ,fun x y hx hy lt => ?_,fun x hx => ⟨_,(val hx).symm⟩⟩
  rw [val hx,val hy]
  exact inc (less hx lt)

/-- Normal form for leaps. The base is read in nested order from v. -/
theorem Leap.place (lp : Leap P Q k l) (f : Fin N → Fin n') (v : Fin n')
    (inc : StrictMono (clock v ∘ f)) (room : (marks (P ∪ Q)).card ≤ N) :
    ∃ τ, (∃ o, Rides (P ∪ Q) τ o v) ∧ (∀ x, Marked (P ∪ Q) x → τ x ∈ Set.range f) ∧
      Lined (relabel τ P) v ∧ Leap (relabel τ P) (relabel τ Q) k l := by
  obtain ⟨o,hP⟩ := lp.planar.lined (lp.matching.mono Finset.subset_union_left) lp.transaction
  obtain ⟨τ,h,hf⟩ := exists_rides (P ∪ Q) o f v inc room
  exact ⟨τ,⟨o,h⟩,hf,hP.relabel (h.mono Finset.subset_union_left),h.leap lp⟩

/-- Normal form for nested crosses. The pairs are read from v. -/
theorem Nested.place (hn : Nested F q) (f : Fin N → Fin n') (v : Fin n')
    (inc : StrictMono (clock v ∘ f)) (room : (marks F).card ≤ N) :
    ∃ τ, (∃ o, Rides F τ o v) ∧ (∀ x, Marked F x → τ x ∈ Set.range f) ∧
      ∃ A : CrossPairs (relabel τ F) v q,
        ∀ i j, i < j → clock v (A.d j) < clock v (A.c i) := by
  obtain ⟨o,A,nest⟩ := hn
  obtain ⟨τ,h,hf⟩ := exists_rides F o f v inc room
  exact ⟨τ,⟨o,h⟩,hf,A.relabel h,h.nested_at A nest⟩

/-- Normal form for successive surface patterns. They are read from v. -/
theorem Successive.place (S : Successive F o g κ) (f : Fin N → Fin n') (v : Fin n')
    (inc : StrictMono (clock v ∘ f)) (room : (marks F).card ≤ N) :
    ∃ τ, Rides F τ o v ∧ (∀ x, Marked F x → τ x ∈ Set.range f) ∧
      Nonempty (Successive (relabel τ F) v g κ) := by
  obtain ⟨τ,h,hf⟩ := exists_rides F o f v inc room
  exact ⟨τ,h,hf,h.successive_at ⟨S⟩⟩

end Place

#print axioms Matching.marks_card
#print axioms CrossPairs.small
#print axioms Nested.small
#print axioms small_surface
#print axioms Successive.small
#print axioms exists_list
#print axioms exists_rides
#print axioms Leap.place
#print axioms Nested.place
#print axioms Successive.place

end GNRS.Bend
