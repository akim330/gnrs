import Proofs.Combinatorics.GNRSColumnSeparationTrace
import Proofs.Combinatorics.GNRSColumnSupport

/-!
# A numbered model for the two planar separation arguments

The contour may number its columns with gaps. Rotate at a chosen
source and subtract its position. At an unused rank, extend the
height profile by the value at the preceding column. This preserves
the order on both arcs, and never creates extra switches.

Every switch skipping a seed strictly, with its partner strictly on
the opposite side, is a terminal tip. The proof below constructs the
`Links.Barrier` used by the actual component refinement, in the rotated
order of the old source.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Separation.Packing

/-- Map a word to a new alphabet, retaining its visit constraints. -/
lemma Word.map {X Y : Type*} {E : X → X → Prop} {P : X → Prop}
    {F : Y → Y → Prop} {Q : Y → Prop} {x y : X} (p : Word E P x y) (f : X → Y)
    (step : ∀ u v, E u v → F (f u) (f v)) (keep : ∀ u, P u → Q (f u)) :
    Word F Q (f x) (f y) := by
  obtain ⟨hx,e⟩ := p
  induction e with
  | refl => exact ⟨keep x hx,.refl⟩
  | tail _ l ih => exact ⟨ih.1,ih.2.tail ⟨ih.finish,step _ _ l.2.1,keep _ l.2.2⟩⟩

end GNRS.Column.Separation.Packing

namespace GNRS.Column.Root.Contour
open SimpleGraph Separation.Packing

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} (D : R.Contour) (a : R.Index)
  {i j k : R.Index} {n m : ℕ} {I : Set ℝ} {s t : ℝ}

/-- Rank zero is the column at the chosen cut of the cyclic order. -/
def code (i : R.Index) := D.pos a i - D.pos a a

@[simp] lemma code_zero : D.code a a = 0 := Nat.sub_self _

lemma code_le : D.code a i ≤ D.code a j ↔ D.pos a i ≤ D.pos a j := by
  have := D.first a i
  have := D.first a j
  unfold code
  omega

lemma code_lt : D.code a i < D.code a j ↔ D.pos a i < D.pos a j := by
  rw [← not_le, D.code_le, not_le]

theorem code_inj : Function.Injective (D.code a) := by
  intro i j h
  exact D.unique a (le_antisymm ((D.code_le a).mp h.le) ((D.code_le a).mp h.ge))

/-- Zero guarantees that the last column of code at most n exists. -/
lemma preceding (n : ℕ) : ∃ i, D.code a i ≤ n ∧ ∀ j, D.code a j ≤ n → D.code a j ≤ D.code a i := by
  let L := Finset.univ.filter (fun i => D.code a i ≤ n)
  have mem (i) : i ∈ L ↔ D.code a i ≤ n := by simp [L]
  obtain ⟨i,hi,largest⟩ := L.exists_max_image (D.code a) ⟨a,(mem a).mpr (by simp)⟩
  exact ⟨i,(mem i).mp hi,fun j hj => largest j ((mem j).mpr hj)⟩

/-- Fill gaps by extending the preceding profile value. -/
def decode (n : ℕ) := (D.preceding a n).choose

theorem decode_mono (h : n ≤ m) : D.pos a (D.decode a n) ≤ D.pos a (D.decode a m) :=
  (D.code_le a).mp ((D.preceding a m).choose_spec.2 _
    ((D.preceding a n).choose_spec.1.trans h))

@[simp] theorem decode_code (i : R.Index) : D.decode a (D.code a i) = i :=
  D.code_inj a (le_antisymm (D.preceding a _).choose_spec.1
    ((D.preceding a _).choose_spec.2 _ le_rfl))

@[simp] theorem decode_zero : D.decode a 0 = a := by
  simpa using D.decode_code a a

/-- Only actual switches in I are links. Repeated copies of a profile
value at unused numbers introduce no spurious edges. -/
def coded (I : Set ℝ) (n m : ℕ) : Prop :=
  ∃ i j, n = D.code a i ∧ m = D.code a j ∧ ∃ t ∈ I, D.links.Switch i j t

lemma coded_symm (e : D.coded a I n m) : D.coded a I m n := by
  obtain ⟨i,j,rfl,rfl,t,ht,sw⟩ := e
  exact ⟨j,i,rfl,rfl,t,ht,D.links.reverse_switch sw⟩

lemma coded_any (e : D.coded a I n m) : D.coded a Set.univ n m := by
  obtain ⟨i,j,rfl,rfl,t,_,sw⟩ := e
  exact ⟨i,j,rfl,rfl,t,Set.mem_univ _,sw⟩

lemma coded_switch (sw : D.links.Switch i j t) : D.coded a Set.univ (D.code a i) (D.code a j) :=
  ⟨i,j,rfl,rfl,t,Set.mem_univ _,sw⟩

lemma coded_self (i : R.Index) : D.coded a Set.univ (D.code a i) (D.code a i) := by
  apply D.coded_switch a (t := 0)
  exact .inl ⟨fun _ h => by omega,o,R.reaches_root _,R.reaches_root _,
    le_rfl,R.lengths.dist_nonneg R.connected _ _⟩

theorem coded_order (I : Set ℝ) : Noncrossing (D.coded a I) := by
  rintro _ _ _ _ ⟨i,j,rfl,rfl,s,_,sw⟩ ⟨u,v,rfl,rfl,t,_,sv⟩ left right outside
  simp only [D.code_lt] at left right outside
  exact D.no_jump sw sv left right outside

/-- A broad-band step projects to a link, allowing a stationary step
when the travel was vertical. -/
lemma coded_step {S : Region D I} {x y : S.Point} (e : Region.step x y) :
    D.coded a Set.univ (D.code a x.col) (D.code a y.col) := by
  rcases e with h | h
  · rw [h]
    exact D.coded_self a _
  · exact D.coded_switch a h.2

/-- A link with a representative strictly on each side is not a
prefix link. It is a tip in the original system, regardless of the
chosen cut. -/
theorem skipped_tip {u v : R.Index} (sw : D.links.Switch i j t)
    (left : D.code a i < D.code a u) (right : D.code a u < D.code a j)
    (out : D.code a v < D.code a i ∨ D.code a j < D.code a v) :
    j = R.mate i ∧ t = R.top i := by
  simp only [D.code_lt] at left right out
  rcases sw with ⟨near,_⟩ | tip
  · have inside := D.cyclic left right
    have nu := (show D.near i j from near) u
    have nv := (show D.near i j from near) v
    rcases out with l | r
    · have := D.cyclic l (left.trans right)
      omega
    · have := D.cyclic (left.trans right) r
      omega
  exact tip

/-- This is an actual barrier for the original vertex pair. The side
predicate is the open interval in the rotated order. Noncrossing forces
any step leaving that interval onto one of the two tip columns. -/
theorem skipped_barrier {x y : V} (sw : D.links.Switch i j t)
    (left : D.code a i < D.code a (.inl x)) (right : D.code a (.inl x) < D.code a j)
    (out : D.code a (.inl y) < D.code a i ∨ D.code a j < D.code a (.inl y)) :
    D.links.Barrier x y (i,t) := by
  obtain ⟨rfl,rfl⟩ := D.skipped_tip a sw left right out
  refine ⟨fun u => D.code a i < D.code a u ∧ D.code a u < D.code a (R.mate i),
    ⟨left,right⟩,by dsimp; omega,?_⟩
  intro u v s sv hu hv
  have ban := D.coded_order a Set.univ _ _ _ _ (D.coded_switch a sw)
    (D.coded_switch a sv) hu.1 hu.2
  have corner : D.code a v = D.code a i ∨ D.code a v = D.code a (R.mate i) := by omega
  have ht := (D.links.switch_bound (D.links.reverse_switch sv)).2
  rcases corner.imp (fun h => D.code_inj a h) (fun h => D.code_inj a h) with rfl|rfl
  · exact ⟨ht,.inl rfl⟩
  rw [R.top_mate] at ht
  exact ⟨ht,.inr (D.links.reverse_switch sw)⟩

#print axioms Word.map
#print axioms code_zero
#print axioms code_le
#print axioms code_lt
#print axioms code_inj
#print axioms preceding
#print axioms decode_mono
#print axioms decode_code
#print axioms decode_zero
#print axioms coded_symm
#print axioms coded_any
#print axioms coded_switch
#print axioms coded_self
#print axioms coded_order
#print axioms coded_step
#print axioms skipped_tip
#print axioms skipped_barrier

end GNRS.Column.Root.Contour
