import Mathlib.Data.Finset.Card

/-!
# Separating the endpoints in a leap pattern

The deletion argument of Kawarabayashi, Thomas and Wollan,
`secSpaths.tex`, Lemma `lem:augmentleap`. On points away from the
transaction endpoints, one column tests which of the two sides of a
path a point belongs to. Only that Boolean test is used here.

Delete the columns separating a pair with positive distance less than
`l`. Each deletion costs at most `l - 1` columns and merges two realized
bit vectors. After at most `k + t` merges either no such pair remains
or every vector is represented by a marked point. The original distance
bound on pairs of marks then gives the required separation.
-/

namespace GNRS.Augment
open Finset
open scoped Classical

variable {C T : Type*} {bit : C → T → Bool} {P Q S : Finset C}
    {X M : Finset T} {x y u v : T} {k l t : ℕ}

/-- Hamming distance restricted to the indicated finite set of columns.
No enumeration of the entire ambient column type is needed. -/
def d (bit : C → T → Bool) (P : Finset C) (x y : T) : ℕ :=
  (P.filter fun p => bit p x ≠ bit p y).card

/-- A distance of zero means that the surviving tests all agree. -/
theorem d_zero_iff_forall : d bit P x y = 0 ↔ ∀ p ∈ P, bit p x = bit p y := by
  simp only [d,card_filter_eq_zero_iff,not_ne_iff]

theorem d_symm (bit : C → T → Bool) (P : Finset C) (x y : T) :
    d bit P x y = d bit P y x := by
  simp only [d,ne_comm]

variable [DecidableEq C]

/-- Use the same codomain after every deletion by resetting entries
outside the set of surviving columns. -/
def color (bit : C → T → Bool) (P : Finset C) (x : T) (p : C) : Bool :=
  if p ∈ P then bit p x else false

/-- The partition is literally equality of the remaining bit vectors. -/
theorem d_zero_iff : d bit P x y = 0 ↔ color bit P x = color bit P y := by
  rw [d_zero_iff_forall]
  constructor
  · intro agree
    funext p
    by_cases h : p ∈ P
    · simp only [color,ite_eq_left h,agree p h]
    simp only [color,ite_eq_right h]
  intro eq p hp
  simpa only [color,ite_eq_left hp] using congrFun eq p

/-- Moving either endpoint within its partition class preserves the
exact distance. In particular this applies to the major endpoints of
a majority equivalent replacement of the paths. -/
theorem d_congr (left : color bit P x = color bit P u)
    (right : color bit P y = color bit P v) : d bit P x y = d bit P u v := by
  unfold d
  congr 1
  ext p
  by_cases h : p ∈ P
  · have l := d_zero_iff_forall.mp (d_zero_iff.mpr left) p h
    have r := d_zero_iff_forall.mp (d_zero_iff.mpr right) p h
    simp only [mem_filter,l,r]
  simp only [mem_filter,h,false_and]

/-- Each discarded column costs at most one unit of distance. -/
theorem d_le_add_deleted (bit : C → T → Bool) (P S : Finset C) (x y : T) :
    d bit P x y ≤ d bit S x y + (P \ S).card := by
  let f (p : C) := bit p x ≠ bit p y
  have sub : P.filter f \ S.filter f ⊆ P \ S := by
    intro p hp
    obtain ⟨h,absent⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,
      fun inside => absent (mem_filter.mpr ⟨inside,(mem_filter.mp h).2⟩)⟩
  rw [Nat.add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card sub) _)

/-- Once the deletion budget is known, even pairs outside the endpoint
set keep the lower bound whenever they started sufficiently far apart. -/
lemma far_after (hk : 1 ≤ k) (loss : (P \ S).card ≤ (2*k-1)*l)
    (far : 2*k*l ≤ d bit P x y) : l ≤ d bit S x y := by
  have scale : 2*k*l = (2*k-1)*l + l := by
    rw [← Nat.succ_mul,show (2*k-1).succ = 2*k by omega]
  have bound := d_le_add_deleted bit P S x y
  omega

/-- Exactly the classes realized by the points in X. -/
noncomputable def classes (bit : C → T → Bool) (P : Finset C) (X : Finset T) :=
  X.image (color bit P)

theorem classes_card_le (bit : C → T → Bool) (P : Finset C) (X : Finset T) :
    (classes bit P X).card ≤ X.card := card_image_le

/-- A deletion never splits a class. If a formerly distinct pair
becomes equal, projection of the realized vectors fails to be injective. -/
lemma merge_lt (sub : S ⊆ P) (hx : x ∈ X) (hy : y ∈ X)
    (diff : d bit P x y ≠ 0) (same : d bit S x y = 0) :
    (classes bit S X).card < (classes bit P X).card := by
  let project (f : C → Bool) (p : C) := if p ∈ S then f p else false
  have comp : project ∘ color bit P = color bit S := by
    funext z p
    by_cases h : p ∈ S
    · simp only [Function.comp_apply,project,color,ite_eq_left h,ite_eq_left (sub h)]
    simp only [Function.comp_apply,project,color,ite_eq_right h]
  have eq : (classes bit P X).image project = classes bit S X := by
    rw [classes,image_image,comp,classes]
  rw [← eq]
  apply Nat.lt_of_le_of_ne card_image_le
  intro h
  have agree : project (color bit P x) = project (color bit P y) := by
    change (project ∘ color bit P) x = (project ∘ color bit P) y
    rw [comp]
    exact d_zero_iff.mp same
  exact diff (d_zero_iff.mpr ((card_image_iff.mp h) (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy) agree))

/-- The spacing condition, allowing equality within a class. -/
def Spaced (bit : C → T → Bool) (P : Finset C) (X : Finset T) (l : ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, d bit P x y = 0 ∨ l ≤ d bit P x y

/-- A bounded number of deletion steps. If the spacing condition does
not yet hold, at least one class was lost in every step. -/
theorem prune (bit : C → T → Bool) (X : Finset T) (l fuel : ℕ) (Q : Finset C) :
    ∃ S ⊆ Q, (Q \ S).card ≤ fuel*(l-1) ∧
      (Spaced bit S X l ∨ (classes bit S X).card + fuel ≤ (classes bit Q X).card) := by
  induction fuel generalizing Q with
  | zero => exact ⟨Q,Subset.rfl,by simp,.inr (by simp)⟩
  | succ n ih =>
    by_cases good : Spaced bit Q X l
    · exact ⟨Q,Subset.rfl,by simp,.inl good⟩
    unfold Spaced at good
    obtain ⟨x,hx⟩ := not_forall.mp good
    obtain ⟨mem,hy⟩ := Classical.not_imp.mp hx
    obtain ⟨y,hy⟩ := not_forall.mp hy
    obtain ⟨member,bad⟩ := Classical.not_imp.mp hy
    obtain ⟨diff,close⟩ := not_or.mp bad
    -- Delete just the separating columns of this pair.
    let R := Q.filter fun p => bit p x = bit p y
    have sub : R ⊆ Q := filter_subset _ _
    have same : d bit R x y = 0 :=
      d_zero_iff_forall.mpr fun _ hp => (mem_filter.mp hp).2
    have fewer := merge_lt sub mem member diff same
    have cost : R.card + d bit Q x y = Q.card :=
      card_filter_add_card_filter_not (fun p => bit p x = bit p y)
    obtain ⟨S,hS,lost,stop⟩ := ih R
    refine ⟨S,hS.trans sub,?_,?_⟩
    · rw [card_sdiff_of_subset (hS.trans sub),Nat.succ_mul]
      rw [card_sdiff_of_subset hS] at lost
      omega
    exact stop.imp_right fun h => by omega

/-- If the total class count is at most the number of mutually separated
marks, every class contains a mark. Two different classes then inherit
the distance between their marks, including in the empty-mark case. -/
theorem spaced_of_marks (hl : 1 ≤ l) (mem : M ⊆ X)
    (far : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → l ≤ d bit S x y)
    (few : (classes bit S X).card ≤ M.card) : Spaced bit S X l := by
  have inj : Set.InjOn (color bit S) M := by
    intro a ha b hb e
    by_contra ne
    have h := far a ha b hb ne
    have eq : d bit S a b = 0 := d_zero_iff.mpr e
    omega
  have eq : classes bit S M = classes bit S X :=
    eq_of_subset_of_card_le (image_subset_image mem) (few.trans_eq (card_image_iff.mpr inj).symm)
  have represented (z : T) (hz : z ∈ X) : ∃ m ∈ M, color bit S m = color bit S z := by
    have h : color bit S z ∈ classes bit S X := mem_image_of_mem _ hz
    rw [← eq] at h
    exact mem_image.mp h
  intro a ha b hb
  obtain ⟨u,hu,eu⟩ := represented a ha
  obtain ⟨v,hv,ev⟩ := represented b hb
  by_cases same : u = v
  · subst v
    exact .inl (d_zero_iff.mpr (eu.symm.trans ev))
  rw [← d_congr eu ev]
  exact .inr (far u hu v hv same)

/-- Charge at most `2*k-1` initial deletions and at most that many
merges of cost `l-1`. This avoids subtracting from a product in ℕ. -/
lemma deletion_budget (hl : 1 ≤ l) (ht : t ≤ k-1) (sub : Q ⊆ P)
    (lost : (P \ Q).card ≤ 2*k-1) (sub' : S ⊆ Q)
    (more : (Q \ S).card ≤ (k+t)*(l-1)) : (P \ S).card ≤ (2*k-1)*l := by
  have n : k+t ≤ 2*k-1 := by omega
  have extra := more.trans (Nat.mul_le_mul_right (l-1) n)
  have total : (2*k-1)*l = (2*k-1)*(l-1) + (2*k-1) := by
    rw [← Nat.mul_succ,show (l-1).succ = l by omega]
  rw [card_sdiff_of_subset sub] at lost
  rw [card_sdiff_of_subset sub'] at extra
  rw [card_sdiff_of_subset (sub'.trans sub)]
  omega

/-- The partition step of `lem:augmentleap`. Initially discard all
columns not in `P₀`, then thin only the remaining columns. All originally
far pairs remain far enough, not just the marked pairs. -/
theorem partition (bit : C → T → Bool) {P₀ : Finset C}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (ht : t ≤ k-1) (sub : P₀ ⊆ P)
    (lost : (P \ P₀).card ≤ 2*k-1) (size : X.card ≤ 2*(k-1)+(t+1))
    (mem : M ⊆ X) (num : M.card = k-1)
    (far : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → 2*k*l ≤ d bit P x y) :
    ∃ S ⊆ P₀, (P \ S).card ≤ (2*k-1)*l ∧
      (∀ x ∈ X, ∀ y ∈ X, d bit S x y = 0 ∨ l ≤ d bit S x y) ∧
      ∀ x y, 2*k*l ≤ d bit P x y → l ≤ d bit S x y := by
  obtain ⟨S,sub',more,stop⟩ := prune bit X l (k+t) P₀
  have loss := deletion_budget hl ht sub lost sub' more
  refine ⟨S,sub',loss,?_,fun _ _ => far_after hk loss⟩
  rcases stop with stop | small
  · exact stop
  refine spaced_of_marks hl mem (fun x hx y hy ne => far_after hk loss (far x hx y hy ne)) ?_
  have bound := classes_card_le bit P₀ X
  omega

/-- A replacement path whose endpoints have different colors has
the required separation even if its minor endpoint is new. -/
theorem Spaced.of_ne (spaced : Spaced bit S X l) (hx : x ∈ X) (hy : y ∈ X)
    (ne : color bit S x ≠ color bit S y) : l ≤ d bit S x y :=
  (spaced x hx y hy).resolve_left (fun h => ne (d_zero_iff.mp h))

/-- All pairwise distances of the major endpoints survive a majority
equivalent replacement, including comparisons with unchanged paths. -/
theorem majority {I : Type*} {a b : I → T}
    (eq : ∀ i, color bit P (b i) = color bit P (a i)) (i j : I) :
    d bit P (b i) (b j) = d bit P (a i) (a j) :=
  d_congr (eq i) (eq j)

#print axioms d
#print axioms d_zero_iff_forall
#print axioms d_symm
#print axioms color
#print axioms d_zero_iff
#print axioms d_congr
#print axioms d_le_add_deleted
#print axioms far_after
#print axioms classes
#print axioms classes_card_le
#print axioms merge_lt
#print axioms Spaced
#print axioms prune
#print axioms spaced_of_marks
#print axioms deletion_budget
#print axioms partition
#print axioms Spaced.of_ne
#print axioms majority

end GNRS.Augment
