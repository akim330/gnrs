import Proofs.Combinatorics.GNRSGrowRank

/-!
# Adding one jump to a leap

Read from the cut v, let x 0 < … < x (m-1) precede a leap with k-1
jumps and let y (m-1) < … < y 0 come after it. The base of the leap is
in nested order from v, so together with the m chords {x j, y j} it
is again in nested order. A new chord goes from a site a among the old
sites to a site b before all x j.

All m new base chords separate b from every old site. If l ≤ m, the
new chord is long enough, and its end b is far enough from the major
ends of the old jumps. The old distances can only grow.
-/

noncomputable section
open scoped Classical
namespace GNRS.Bend

variable {n k l m : ℕ} {P Q M N : Family n} {v a b s t : Fin n} {x y : Fin m → Fin n}

/-- The chords joining x j to y j. -/
abbrev rungs (x y : Fin m → Fin n) : Family n :=
  Finset.univ.image fun j => ({x j,y j} : Chord n)

theorem Matching.union (hM : Matching M) (hN : Matching N)
    (apart : ∀ z, Marked M z → ¬ Marked N z) : Matching (M ∪ N) := by
  constructor
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (hM.two p) (hN.two p)
  intro p q hp hq z hz hz'
  rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
  · exact hM.unique hp hq hz hz'
  · exact (apart z ⟨p,hp,hz⟩ ⟨q,hq,hz'⟩).elim
  · exact (apart z ⟨q,hq,hz'⟩ ⟨p,hp,hz⟩).elim
  exact hN.unique hp hq hz hz'

theorem Lined.matching (h : Lined P v) : Matching P := by
  obtain ⟨m,A,down,e⟩ := h
  rw [← e]
  have inj : Function.Injective A.y := fun i j e =>
    (show StrictAnti (clock v ∘ A.y) from down).injective (congrArg (clock v) e)
  constructor
  · intro p hp
    obtain ⟨i,rfl⟩ := A.mem_family.mp hp
    exact Finset.card_pair (A.distinct i i)
  intro p q hp hq z hz hz'
  obtain ⟨i,rfl⟩ := A.mem_family.mp hp
  obtain ⟨j,rfl⟩ := A.mem_family.mp hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz hz'
  have ij : i = j := by
    rcases hz with rfl | rfl <;> rcases hz' with e | e
    · exact A.first.injective (congrArg (clock v) e)
    · exact (A.distinct i j e).elim
    · exact (A.distinct j i e.symm).elim
    exact inj e
  rw [ij]

/-- Parallel chords in nested order. -/
theorem rungs_lined (inc : StrictMono (clock v ∘ x)) (dec : StrictAnti (clock v ∘ y))
    (xy : ∀ i j, clock v (x i) < clock v (y j)) : Lined (rungs x y) v :=
  ⟨m,⟨x,y,fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i),inc,xy⟩,dec,rfl⟩

/-- Put parallel chords around a base in nested order. -/
theorem Lined.frame (hP : Lined P v) (inc : StrictMono (clock v ∘ x))
    (dec : StrictAnti (clock v ∘ y)) (xy : ∀ i j, clock v (x i) < clock v (y j))
    (old : ∀ z, Marked P z → ∀ j, clock v (x j) < clock v z ∧ clock v z < clock v (y j)) :
    Lined (P ∪ rungs x y) v := by
  obtain ⟨w,A,down,e⟩ := hP
  have ox (i) := old _ (A.marked_x i)
  have oy (i) := old _ (A.marked_y i)
  let B : Row (P ∪ rungs x y) v (m+w) :=
    { x := Fin.append x A.x
      y := Fin.append y A.y
      chord := by
        intro i
        cases i using Fin.addCases with
        | left i =>
          simp only [Fin.append_left]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        | right i =>
          simp only [Fin.append_right]
          exact Finset.mem_union_left _ (A.chord i)
      first := by
        intro i j ij
        cases i using Fin.addCases with
        | left i =>
          cases j using Fin.addCases with
          | left j =>
            simp only [Function.comp_apply,Fin.append_left]
            exact inc (Fin.lt_def.mpr (Fin.lt_def.mp ij))
          | right j =>
            simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
            exact (ox j i).1
        | right i =>
          cases j using Fin.addCases with
          | left j =>
            have := Fin.lt_def.mp ij
            simp only [Fin.val_natAdd,Fin.val_castAdd] at this
            omega
          | right j =>
            simp only [Function.comp_apply,Fin.append_right]
            exact A.first (by simpa using ij)
      apart := by
        intro i j
        cases i using Fin.addCases with
        | left i =>
          cases j using Fin.addCases with
          | left j => simpa only [Fin.append_left] using xy i j
          | right j => simpa only [Fin.append_left,Fin.append_right] using (oy j i).1
        | right i =>
          cases j using Fin.addCases with
          | left j => simpa only [Fin.append_left,Fin.append_right] using (ox i j).2
          | right j => simpa only [Fin.append_right] using A.apart i j }
  refine ⟨_,B,?_,B.sub.antisymm ?_⟩
  · intro i j ij
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        simp only [B,Function.comp_apply,Fin.append_left]
        exact dec (Fin.lt_def.mpr (Fin.lt_def.mp ij))
      | right j =>
        simp only [B,Function.comp_apply,Fin.append_left,Fin.append_right]
        exact (oy j i).2
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        have := Fin.lt_def.mp ij
        simp only [Fin.val_natAdd,Fin.val_castAdd] at this
        omega
      | right j =>
        simp only [B,Function.comp_apply,Fin.append_right]
        exact down (by simpa using ij)
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rw [← e] at hp
    obtain ⟨i,rfl⟩ := A.mem_family.mp hp
    exact B.mem_family.mpr ⟨Fin.natAdd m i,by simp [B]⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact B.mem_family.mpr ⟨Fin.castAdd w i,by simp [B]⟩

/-- All m parallel chords separate an inner site from an outer one. -/
theorem rungs_distance (inc : StrictMono (clock v ∘ x))
    (inner : ∀ j, clock v (x j) < clock v s ∧ clock v s < clock v (y j))
    (outer : ∀ j, clock v t < clock v (x j)) : m ≤ leapDistance (rungs x y) s t := by
  let A : Row (rungs x y) v m :=
    ⟨x,y,fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i),inc,
      fun i j => (inner i).1.trans (inner j).2⟩
  have size : (rungs x y).card = m := A.size
  unfold leapDistance
  rw [Finset.filter_true_of_mem,size]
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  have h₁ := inner i
  have h₂ := outer i
  have out : ∀ z, clock v z ≠ clock v (x i) → clock v z ≠ clock v (y i) →
      z ∉ ({x i,y i} : Chord n) := by
    intro z hx hy mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    exact mem.elim (fun e => hx (congrArg _ e)) (fun e => hy (congrArg _ e))
  rw [separates_clock (h₁.1.trans h₁.2) (out s (by omega) (by omega))
    (out t (by omega) (by omega))]
  omega

/-- One more jump. The base stays in nested order from the same cut. -/
theorem Leap.grow (lp : Leap P Q (k-1) l) (hk : 1 ≤ k) (hP : Lined P v) (lm : l ≤ m)
    (inc : StrictMono (clock v ∘ x)) (dec : StrictAnti (clock v ∘ y))
    (old : ∀ z, Marked (P ∪ Q) z → ∀ j,
      clock v (x j) < clock v z ∧ clock v z < clock v (y j))
    (ha : ∀ j, clock v (x j) < clock v a ∧ clock v a < clock v (y j))
    (hb : ∀ j, clock v b < clock v (x j))
    (fa : ¬ Marked (P ∪ Q) a) (fb : ¬ Marked (P ∪ Q) b) (ab : a ≠ b) :
    Leap (P ∪ rungs x y) (insert {a,b} Q) k l ∧ Lined (P ∪ rungs x y) v := by
  have xy (i j) := (ha i).1.trans (ha j).2
  have hR := rungs_lined inc dec xy
  have oldP (z) (hz : Marked P z) := old z (hz.mono Finset.subset_union_left)
  have oldQ (z) (hz : Marked Q z) := old z (hz.mono Finset.subset_union_right)
  have hB := hP.frame inc dec xy oldP
  -- A site strictly inside, or before, all new base chords is not on them.
  have inR {z} (hz : Marked (rungs x y) z) : ∃ j, z = x j ∨ z = y j := by
    obtain ⟨p,hp,hz⟩ := hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨j,by simpa using hz⟩
  have offIn {z} (hz : ∀ j, clock v (x j) < clock v z ∧ clock v z < clock v (y j)) :
      ¬ Marked (rungs x y) z := by
    intro m
    obtain ⟨j,rfl | rfl⟩ := inR m
    · exact lt_irrefl _ (hz j).1
    exact lt_irrefl _ (hz j).2
  have offB : ¬ Marked (rungs x y) b := by
    intro m
    obtain ⟨j,rfl | rfl⟩ := inR m
    · exact lt_irrefl _ (hb j)
    exact lt_irrefl _ ((hb j).trans (xy j j))
  have all : P ∪ rungs x y ∪ insert {a,b} Q = insert {a,b} (P ∪ Q ∪ rungs x y) := by
    ext p
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto
  have split {z} (hz : Marked (P ∪ Q ∪ rungs x y) z) :
      Marked (P ∪ Q) z ∨ Marked (rungs x y) z := by
    obtain ⟨p,hp,hz⟩ := hz
    exact (Finset.mem_union.mp hp).imp (fun h => ⟨p,h,hz⟩) (fun h => ⟨p,h,hz⟩)
  have new : ({a,b} : Chord n) ∉ Q := fun h =>
    fa ⟨_,Finset.mem_union_right _ h,by simp⟩
  have far {s} (hs : ∀ j, clock v (x j) < clock v s ∧ clock v s < clock v (y j)) :
      l ≤ leapDistance (P ∪ rungs x y) s b :=
    (lm.trans (rungs_distance inc hs hb)).trans (leapDistance_mono Finset.subset_union_right _ _)
  refine ⟨⟨?_,?_,hB.transaction,hB.planar,?_,?_,?_⟩,hB⟩
  · rw [all]
    refine (lp.matching.union hR.matching fun z hz => offIn (old z hz)).insert ?_ ?_ ab
    · exact fun h => (split h).elim fa (offIn ha)
    exact fun h => (split h).elim fb offB
  · rw [Finset.disjoint_insert_right]
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact fa ⟨_,Finset.mem_union_left _ h,by simp⟩
      exact offIn ha ⟨_,h,by simp⟩
    rw [Finset.disjoint_union_left]
    refine ⟨lp.disjoint,Finset.disjoint_left.mpr fun p hp hq => ?_⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    exact offIn (oldQ (x j) ⟨_,hq,by simp⟩) ⟨_,hp,by simp⟩
  · rw [Finset.card_insert_of_notMem new,lp.card]
    omega
  · intro q hq s hs t ht ne
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact (ne rfl).elim
      · exact far ha
      · rw [leapDistance_comm]
        exact far ha
      exact (ne rfl).elim
    exact (lp.long q hq s hs t ht ne).trans (leapDistance_mono Finset.subset_union_left _ _)
  obtain ⟨e,he,apart⟩ := lp.major
  have old' {q} (hq : q ∈ Q) := far (oldQ (e q) ⟨q,hq,he q hq⟩)
  have stay {q} (hq : q ∈ Q) : q ≠ {a,b} := fun h => new (h ▸ hq)
  refine ⟨Function.update e {a,b} b,?_,?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp
    rw [Function.update_of_ne (stay hq)]
    exact he q hq
  intro q hq r hr ne
  rcases Finset.mem_insert.mp hq with rfl | hq <;> rcases Finset.mem_insert.mp hr with rfl | hr
  · exact (ne rfl).elim
  · rw [Function.update_self,Function.update_of_ne (stay hr),leapDistance_comm]
    exact old' hr
  · rw [Function.update_self,Function.update_of_ne (stay hq)]
    exact old' hq
  rw [Function.update_of_ne (stay hq),Function.update_of_ne (stay hr)]
  exact (apart q hq r hr ne).trans (leapDistance_mono Finset.subset_union_left _ _)

#print axioms Matching.union
#print axioms Lined.matching
#print axioms rungs_lined
#print axioms Lined.frame
#print axioms rungs_distance
#print axioms Leap.grow

end GNRS.Bend
