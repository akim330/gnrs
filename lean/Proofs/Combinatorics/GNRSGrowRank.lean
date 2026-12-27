import Proofs.Combinatorics.GNRSGrowLine

/-!
# Leaps with a small base

Read the base in nested order. The chords enclosing a site z are the first h(z) ones for
some number h(z). Two sites off the base are separated by exactly the
chords whose index lies between their numbers. So for each site it is
enough to keep the next l chords. Taking these for the lower end of
every jump and for every major end leaves at most 2kl base chords.
-/

noncomputable section
open scoped Classical
namespace GNRS.Bend

variable {n k l m : ℕ} {P Q : Family n} {a b x y v : Fin n}

/-- For a chord read as a < b from the cut v, separating two other
sites means that exactly one of them lies between a and b. -/
theorem separates_clock (ab : clock v a < clock v b) (hx : x ∉ ({a,b} : Chord n))
    (hy : y ∉ ({a,b} : Chord n)) :
    Separates {a,b} x y ↔ ¬ ((clock v a < clock v x ∧ clock v x < clock v b) ↔
      (clock v a < clock v y ∧ clock v y < clock v b)) := by
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx hy
  have xa := (clock_injective v).ne hx.1
  have xb := (clock_injective v).ne hx.2
  have ya := (clock_injective v).ne hy.1
  have yb := (clock_injective v).ne hy.2
  simp only [Separates,Finset.mem_insert,Finset.mem_singleton,exists_eq_or_imp,
    exists_eq_left,between_clock v]
  omega

/-- A set of indices closed downwards is an initial segment. -/
private theorem initial (S : Finset (Fin m)) (down : ∀ i j, j ≤ i → i ∈ S → j ∈ S) (i : Fin m) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have sub : Finset.Iic i ⊆ S := fun j hj => down i j (Finset.mem_Iic.mp hj) hi
    have := Finset.card_le_card sub
    rw [Fin.card_Iic] at this
    omega
  intro lt
  by_contra no
  have sub : S ⊆ Finset.Iio i := by
    intro j hj
    rw [Finset.mem_Iio]
    by_contra le
    exact no (down j i (not_lt.mp le) hj)
  have := Finset.card_le_card sub
  rw [Fin.card_Iio] at this
  omega

/-- Each site has a number h and a set C of at most l base chords. If
the base separates a from a site b with larger number at least l times,
then so does the small set C a. -/
theorem Lined.blocks (hP : Lined P v) (l : ℕ) :
    ∃ (h : Fin n → ℕ) (C : Fin n → Family n), (∀ a, C a ⊆ P ∧ (C a).card ≤ l) ∧
      ∀ a b, ¬ Marked P a → ¬ Marked P b → l ≤ leapDistance P a b → h a ≤ h b →
        l ≤ leapDistance (C a) a b := by
  obtain ⟨m,A,down,e⟩ := hP
  let S (z : Fin n) : Finset (Fin m) := Finset.univ.filter fun i =>
    clock v (A.x i) < clock v z ∧ clock v z < clock v (A.y i)
  let h (z : Fin n) := (S z).card
  have low (z) (i : Fin m) :
      (clock v (A.x i) < clock v z ∧ clock v z < clock v (A.y i)) ↔ i.val < h z := by
    rw [← initial (S z) ?_ i]
    · simp [S]
    intro i j ji hi
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    have h₁ := A.first.monotone ji
    have h₂ := (show StrictAnti (clock v ∘ A.y) from down).antitone ji
    exact ⟨h₁.trans_lt hi.1,hi.2.trans_le h₂⟩
  have cap (z) : h z ≤ m := (Finset.card_le_univ _).trans (Fintype.card_fin m).le
  have sep {a b} (ha : ¬ Marked P a) (hb : ¬ Marked P b) (i : Fin m) :
      Separates {A.x i,A.y i} a b ↔ ¬ (i.val < h a ↔ i.val < h b) := by
    rw [separates_clock (A.apart i i) (fun m => ha ⟨_,A.chord i,m⟩)
      (fun m => hb ⟨_,A.chord i,m⟩),low,low]
  -- The base distance is at most the difference of the two numbers.
  have dist {a b} (ha : ¬ Marked P a) (hb : ¬ Marked P b) (ab : h a ≤ h b) :
      leapDistance P a b ≤ h b - h a := by
    have sub : (P.filter fun p => Separates p a b) ⊆
        (Finset.univ.filter fun i : Fin m => h a ≤ i.val ∧ i.val < h b).image
          fun i => ({A.x i,A.y i} : Chord n) := by
      intro p hp
      obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
      rw [← e] at hp
      obtain ⟨i,rfl⟩ := A.mem_family.mp hp
      have := (sep ha hb i).mp hs
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
    rw [← Nat.card_Ico]
    refine Finset.card_le_card_of_injOn Fin.val (fun i hi => ?_) Fin.val_injective.injOn
    simpa using hi
  let f (a) (fit : h a + l ≤ m) (i : Fin l) : Fin m := ⟨h a + i.val,by omega⟩
  have inc (a) (fit : h a + l ≤ m) : StrictMono (f a fit) := by
    intro i j ij
    simp only [f,Fin.lt_def] at ij ⊢
    omega
  -- Keep the next l chords, when there are that many.
  let C (a : Fin n) : Family n :=
    if fit : h a + l ≤ m then (A.select (f a fit) (inc a fit)).family else ∅
  refine ⟨h,C,fun a => ?_,fun a b ha hb far ab => ?_⟩
  · by_cases fit : h a + l ≤ m
    · simp only [C,dite_eq_left fit]
      exact ⟨Row.sub _,(Row.size _).le⟩
    simp [C,dite_eq_right fit]
  have fit : h a + l ≤ m := by
    have := dist ha hb ab
    have := cap b
    omega
  have room : h a + l ≤ h b := by
    have := dist ha hb ab
    omega
  simp only [C,dite_eq_left fit,leapDistance]
  rw [Finset.filter_true_of_mem,Row.size]
  intro p hp
  obtain ⟨i,rfl⟩ := Row.mem_family _ |>.mp hp
  refine (sep ha hb (f a fit i)).mpr ?_
  simp only [f]
  omega

/-- The ends of the jumps are off the base. -/
theorem Leap.free (lp : Leap P Q k l) {q : Chord n} (hq : q ∈ Q) (hx : x ∈ q) :
    ¬ Marked P x := by
  rintro ⟨p,hp,hx'⟩
  have e := lp.matching.unique (Finset.mem_union_left _ hp) (Finset.mem_union_right _ hq) hx' hx
  exact Finset.disjoint_left.mp lp.disjoint hp (e ▸ hq)

/-- A leap needs at most 2kl base chords (KTW Lemma 6.3). -/
theorem Leap.small (lp : Leap P Q k l) :
    ∃ P' ⊆ P, Leap P' Q k l ∧ P'.card ≤ 2*k*l := by
  obtain ⟨o,hP⟩ := lp.planar.lined (lp.matching.mono Finset.subset_union_left) lp.transaction
  obtain ⟨h,C,hC,far⟩ := hP.blocks l
  obtain ⟨t,ht,apart⟩ := lp.major
  have two (q) (hq : q ∈ Q) := lp.matching.two q (Finset.mem_union_right _ hq)
  have pick : ∀ q : Chord n, ∃ a, q ∈ Q → a ∈ q ∧ ∀ b ∈ q, h a ≤ h b := by
    intro q
    by_cases hq : q ∈ Q
    · have ne : q.Nonempty := Finset.card_pos.mp (by rw [two q hq]; omega)
      obtain ⟨a,ha,least⟩ := Finset.exists_min_image q h ne
      exact ⟨a,fun _ => ⟨ha,least⟩⟩
    exact ⟨t q,fun hq' => (hq hq').elim⟩
  choose low hlow using pick
  let P' := Q.biUnion fun q => C (low q) ∪ C (t q)
  have sub : P' ⊆ P := Finset.biUnion_subset.mpr fun q _ =>
    Finset.union_subset (hC _).1 (hC _).1
  have subLow (q) (hq : q ∈ Q) : C (low q) ⊆ P' :=
    Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem (fun q => C (low q) ∪ C (t q)) hq)
  have subMajor (q) (hq : q ∈ Q) : C (t q) ⊆ P' :=
    Finset.subset_union_right.trans (Finset.subset_biUnion_of_mem (fun q => C (low q) ∪ C (t q)) hq)
  refine ⟨P',sub,⟨lp.matching.mono (Finset.union_subset_union_left sub),
    lp.disjoint.mono_left sub,lp.transaction.mono sub,lp.planar.mono sub,lp.card,?_,
    t,ht,?_⟩,?_⟩
  · intro q hq x hx y hy ne
    obtain ⟨hl,least⟩ := hlow q hq
    have eq := lp.matching.pair (Finset.mem_union_right _ hq) hx hy ne
    have cases := (Finset.ext_iff.mp eq (low q)).mp hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at cases
    rcases cases with e | e
    · have := far x y (lp.free hq hx) (lp.free hq hy) (lp.long q hq x hx y hy ne)
        (e ▸ least y hy)
      exact this.trans (leapDistance_mono (e ▸ subLow q hq) x y)
    have := far y x (lp.free hq hy) (lp.free hq hx) (lp.long q hq y hy x hx ne.symm)
      (e ▸ least x hx)
    rw [leapDistance_comm]
    exact this.trans (leapDistance_mono (e ▸ subLow q hq) y x)
  · intro q hq r hr ne
    have fq := lp.free hq (ht q hq)
    have fr := lp.free hr (ht r hr)
    rcases le_total (h (t q)) (h (t r)) with le | le
    · exact (far _ _ fq fr (apart q hq r hr ne) le).trans
        (leapDistance_mono (subMajor q hq) _ _)
    rw [leapDistance_comm]
    exact (far _ _ fr fq (apart r hr q hq ne.symm) le).trans
      (leapDistance_mono (subMajor r hr) _ _)
  calc P'.card ≤ Q.card * (2*l) := Finset.card_biUnion_le_card_mul _ _ _ fun q _ =>
        (Finset.card_union_le _ _).trans (by have := (hC (low q)).2; have := (hC (t q)).2; omega)
    _ = 2*k*l := by rw [lp.card]; ring

#print axioms separates_clock
#print axioms Lined.blocks
#print axioms Leap.free
#print axioms Leap.small

end GNRS.Bend
