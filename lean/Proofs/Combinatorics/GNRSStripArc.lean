import Proofs.Combinatorics.GNRSStripTwo

/-!
# Attaching crossed paths to a pair of exterior grids

We have two banks of gates, the top in increasing column order and
the bottom in decreasing order. A spare connecting bar at either end
of the two banks allows a path to turn around that end. We include
both copies of the left spare bar in the numbering, as ranks zero and
last, and only use mutually disjoint intervals of the resulting cycle.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set

variable {V : Type*} {m : ℕ} {G : SimpleGraph V} {J D P Q : Set V} {g : Fin m → V}
  {A B : ℕ → Set V} {L R : ℕ} {i j k l : Fin m}

/-- Ranks increase around both banks from the left spare bar
through the right spare bar and back. -/
structure Ranks (m : ℕ) where
  last : ℕ
  turn : ℕ
  lt : turn < last
  pos : 0 < turn
  rank : Fin m → ℕ
  mono : StrictMono rank
  start : ∀ i, 0 < rank i
  stop : ∀ i, rank i < last
  avoid : ∀ i, rank i ≠ turn

/-- An interval is closed and its endpoints are both usable. -/
structure Span where
  lo : ℕ
  hi : ℕ

def Span.holds (X : Span) (r : ℕ) : Prop := X.lo ≤ r ∧ r ≤ X.hi

/-- The two spans have no common rank even after identifying the
first and last ranks of the same left spare bar. -/
def Span.Apart (X Y : Span) (n : ℕ) : Prop :=
  ∀ x y, X.holds x → Y.holds y →
    x ≠ y ∧ (x ≠ 0 ∨ y ≠ n) ∧ (x ≠ n ∨ y ≠ 0)

lemma Span.Apart.symm {X Y : Span} {n : ℕ} (h : X.Apart Y n) : Y.Apart X n := by
  intro x y hx hy
  obtain ⟨a,b,c⟩ := h y x hy hx
  exact ⟨a.symm,c.symm,b.symm⟩

/-- At each ordinary rank the connected cell contains one gate.
The bend ranks need no gate and comprise the spare bars. Outside
the gates all the cells are disjoint from the interior J. -/
structure Rail (G : SimpleGraph V) (J D : Set V) (g : Fin m → V) extends Ranks m where
  cell : ℕ → Set V
  inside : J ⊆ D
  sub : ∀ ⦃r⦄, r ≤ last → cell r ⊆ D
  conn : ∀ ⦃r⦄, r ≤ last → (G.induce (cell r)).Connected
  dis : ∀ ⦃r s⦄, r ≤ last → s ≤ last → r ≠ s → (r ≠ 0 ∨ s ≠ last) →
    (r ≠ last ∨ s ≠ 0) → Disjoint (cell r) (cell s)
  touch : ∀ ⦃r⦄, r < last → Touch G (cell r) (cell (r+1))
  gate : ∀ i, g i ∈ cell (rank i)
  avoidJ : ∀ ⦃r⦄, r ≤ last → Disjoint J (cell r)

/-- Consecutive cells along the rail form one connected set. -/
def segment (W : ℕ → Set V) (X : Span) := {v | ∃ r, X.holds r ∧ v ∈ W r}

lemma segment_conn {u : ℕ} {W : ℕ → Set V} (conn : ∀ ⦃r⦄, r ≤ u → (G.induce (W r)).Connected)
    (step : ∀ ⦃r⦄, r < u → Touch G (W r) (W (r+1)))
    {X : Span} (le : X.lo ≤ X.hi) (hi : X.hi ≤ u) : (G.induce (segment W X)).Connected := by
  obtain ⟨x,y⟩ := X
  change x ≤ y at le
  change y ≤ u at hi
  induction y, le using Nat.le_induction with
  | base =>
    have eq : segment W ⟨x,x⟩ = W x := by
      ext v
      exact ⟨fun ⟨r,⟨a,b⟩,h⟩ => (show r = x from le_antisymm b a) ▸ h, fun h => ⟨x,⟨le_rfl,le_rfl⟩,h⟩⟩
    rw [eq]
    exact conn hi
  | succ y xy ih =>
    have eq : segment W ⟨x,y+1⟩ = segment W ⟨x,y⟩ ∪ W (y+1) := by
      ext v
      change (∃ r, (x ≤ r ∧ r ≤ y+1) ∧ v ∈ W r) ↔
        (∃ r, (x ≤ r ∧ r ≤ y) ∧ v ∈ W r) ∨ v ∈ W (y+1)
      constructor
      · rintro ⟨r,⟨a,b⟩,h⟩
        rcases b.eq_or_lt with rfl|lt
        · exact .inr h
        exact .inl ⟨_,⟨a,by omega⟩,h⟩
      rintro (⟨r,⟨a,b⟩,h⟩|h)
      · exact ⟨_,⟨a,by omega⟩,h⟩
      exact ⟨_,⟨by omega,le_rfl⟩,h⟩
    rw [eq]
    exact ((step hi).mono (S := segment W ⟨x,y⟩) (fun _ h => ⟨y,⟨xy,le_rfl⟩,h⟩) Subset.rfl).join
      (ih (by omega)) (conn hi)

namespace Rail
variable (T : Rail G J D g) {X Y Z W : Span}

def strip (X : Span) := segment T.cell X

lemma strip_dis (x : X.hi ≤ T.last) (y : Y.hi ≤ T.last) (a : X.Apart Y T.last) :
    Disjoint (T.strip X) (T.strip Y) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨r,u,h⟩ ⟨s,w,k⟩
  obtain ⟨ne,b,c⟩ := a r s u w
  exact Set.disjoint_left.mp (T.dis (u.2.trans x) (w.2.trans y) ne b c) h k

lemma strip_sub (x : X.hi ≤ T.last) : T.strip X ⊆ D := by
  rintro v ⟨r,h,m⟩
  exact T.sub (h.2.trans x) m

lemma thread_dis (p : Thread G (J ∪ Set.range g) (Set.range g) (g i) (g k) P)
    (u : X.holds (T.rank i)) (w : Z.holds (T.rank k))
    (x : X.hi ≤ T.last) (y : Y.hi ≤ T.last) (z : Z.hi ≤ T.last)
    (a : X.Apart Y T.last) (b : Z.Apart Y T.last) : Disjoint P (T.strip Y) := by
  apply Set.disjoint_left.mpr
  intro v h m
  rcases p.sub h with old|mark
  · obtain ⟨r,f,t⟩ := m
    exact Set.disjoint_left.mp (T.avoidJ (f.2.trans y)) old t
  rcases p.ends v h mark with rfl|rfl
  · exact Set.disjoint_left.mp (T.strip_dis x y a) ⟨_,u,T.gate i⟩ m
  exact Set.disjoint_left.mp (T.strip_dis z y b) ⟨_,w,T.gate k⟩ m

/-- Attach the two horizontal extensions of a thread. -/
def lift (P : Set V) (X Z : Span) := P ∪ T.strip X ∪ T.strip Z

lemma lift_good (p : Thread G (J ∪ Set.range g) (Set.range g) (g i) (g k) P)
    (u : X.holds (T.rank i)) (w : Z.holds (T.rank k))
    (x : X.hi ≤ T.last) (z : Z.hi ≤ T.last) :
    T.lift P X Z ⊆ D ∧ (G.induce (T.lift P X Z)).Connected := by
  have inside : P ⊆ D := by
    intro v h
    rcases p.sub h with old|⟨r,rfl⟩
    · exact T.inside old
    exact T.sub (T.stop r).le (T.gate r)
  refine ⟨union_subset (union_subset inside (T.strip_sub x)) (T.strip_sub z),?_⟩
  have joined : (G.induce (P ∪ T.strip X)).Connected :=
    induce_union_connected p.conn.preconnected
      (segment_conn T.conn T.touch (u.1.trans u.2) x).preconnected ⟨_,p.left,_,u,T.gate i⟩
  exact induce_union_connected joined.preconnected
    (segment_conn T.conn T.touch (w.1.trans w.2) z).preconnected
    ⟨_,.inl p.right,_,w,T.gate k⟩

lemma lift_dis (p : Thread G (J ∪ Set.range g) (Set.range g) (g i) (g k) P)
    (q : Thread G (J ∪ Set.range g) (Set.range g) (g j) (g l) Q)
    (apart : Disjoint P Q)
    (u : X.holds (T.rank i)) (v : Y.holds (T.rank j))
    (w : Z.holds (T.rank k)) (t : W.holds (T.rank l))
    (x : X.hi ≤ T.last) (y : Y.hi ≤ T.last) (z : Z.hi ≤ T.last) (s : W.hi ≤ T.last)
    (a : X.Apart Y T.last) (b : X.Apart W T.last)
    (c : Z.Apart Y T.last) (d : Z.Apart W T.last) :
    Disjoint (T.lift P X Z) (T.lift Q Y W) := by
  simp only [lift,Set.disjoint_union_left,Set.disjoint_union_right]
  exact ⟨⟨⟨⟨apart,(T.thread_dis q v t y x s a.symm b.symm).symm⟩,
    (T.thread_dis q v t y z s c.symm d.symm).symm⟩,
    ⟨⟨T.thread_dis p u w x y z a c,T.strip_dis x y a⟩,
      T.strip_dis z y c⟩⟩,
    ⟨⟨T.thread_dis p u w x s z b d,T.strip_dis x s b⟩,
      T.strip_dis z s d⟩⟩

end Rail

#print axioms Ranks
#print axioms Span.holds
#print axioms Span.Apart
#print axioms Span.Apart.symm
#print axioms Rail
#print axioms segment
#print axioms segment_conn
#print axioms Rail.strip
#print axioms Rail.strip_dis
#print axioms Rail.strip_sub
#print axioms Rail.thread_dis
#print axioms Rail.lift
#print axioms Rail.lift_good
#print axioms Rail.lift_dis
end GNRS.Strip
