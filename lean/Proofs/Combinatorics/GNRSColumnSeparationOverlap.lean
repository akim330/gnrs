import Proofs.Combinatorics.GNRSColumnSeparationPacking

/-!
# Disjoint short traversals cannot overlap on an ordered arc

This is a discrete version of `ord:overlap` in the pinned `ordered.tex`.
We cut the circular order at the minimum column. Each path lives in a
connected set of columns. Two disjoint connected sets cannot alternate
around a noncrossing circle. Thus **four** strictly ordered observations,
alternating between the two sets, already give a contradiction. No
parametrization or intermediate value theorem is needed. The final
lemma obtains the four observations from overlapping profile ranges
and bounded jumps at switches.
-/

noncomputable section
namespace GNRS.Column.Separation.Packing.Word
open Relation

variable {X : Type*} {E : X → X → Prop} {P : X → Prop} {x y z : X}

lemma reverse (h : Word E P x y) (symm : ∀ i j, E i j → E j i) : Word E P y x := by
  obtain ⟨hx,word⟩ := h
  induction word with
  | refl => exact ⟨hx,.refl⟩
  | tail _ step ih =>
    exact ⟨step.2.2,.head ⟨step.2.2,symm _ _ step.2.1,step.1⟩ ih.2⟩

lemma join (h : Word E P x y) (k : Word E P y z) : Word E P x z :=
  ⟨h.1,h.2.trans k.2⟩

lemma weaken {Q : X → Prop} (h : Word E P x y) (imp : ∀ u, P u → Q u) : Word E Q x y :=
  ⟨imp _ h.1, ReflTransGen.mono
    (fun u v s => ⟨imp u s.1,s.2.1,imp v s.2.2⟩) x y h.2⟩

/-- Stop immediately before the first exit from a predicate. This keeps
the entire prefix inside, regardless of later re-entries. -/
theorem stop (h : Word E P x y) (A : X → Prop) (hx : A x) (hy : ¬ A y) :
    ∃ u v, Word E (fun t => P t ∧ A t) x u ∧ E u v ∧ ¬ A v := by
  obtain ⟨start,word⟩ := h
  have aux : Word E (fun t => P t ∧ A t) x y ∨
      ∃ u v, Word E (fun t => P t ∧ A t) x u ∧ E u v ∧ ¬ A v := by
    clear hy
    induction word with
    | refl => exact .inl ⟨⟨start,hx⟩,.refl⟩
    | @tail u v _ step ih =>
      rcases ih with keep | leave
      · by_cases hv : A v
        · exact .inl ⟨keep.1,keep.2.tail ⟨keep.finish,step.2.1,step.2.2,hv⟩⟩
        · exact .inr ⟨u,v,keep,step.2.1,hv⟩
      · exact .inr leave
  exact aux.resolve_left fun k => hy k.finish.2

end GNRS.Column.Separation.Packing.Word

namespace GNRS.Column.Separation.Ordered
open Packing

variable {E link : ℕ → ℕ → Prop} {P Q : ℕ → Prop} {q : ℕ → ℝ} {peak : ℕ}

/-- A column set connected by the allowed narrow-band steps. -/
def Joined (E : ℕ → ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ u v, P u → P v → Word E P u v

/-- A path from a to c crosses the boundary of the interval (b,d).
The crossing edge forces the path from b to d to meet its endpoint. -/
theorem alternate (nc : Noncrossing link) (symm : ∀ i j, E i j → E j i)
    (links : ∀ i j, E i j → link i j)
    (apart : ∀ i, P i → Q i → False) {a b c d : ℕ}
    (left : Word E P a c) (right : Word E Q b d)
    (ab : a < b) (bc : b < c) (cd : c < d) : False := by
  obtain ⟨u,v,hu,hv,e,inside,out⟩ := (left.reverse symm).exit
    (fun i => b < i ∧ i < d) ⟨bc,cd⟩ (by omega)
  have vb : v ≠ b := fun eq => apart b (eq ▸ hv) right.1
  have vd : v ≠ d := fun eq => apart d (eq ▸ hv) right.finish
  rcases lt_or_ge v b with low | high
  · obtain ⟨i,hi,h⟩ := chord nc id links (links _ _ (symm u v e)) right
      ⟨low,inside.1⟩ (by simp only [id]; omega)
    simp only [id] at h
    rcases h with h|h
    · exact apart i (h.symm ▸ hv) hi
    · exact apart i (h.symm ▸ hu) hi
  · obtain ⟨i,hi,h⟩ := chord nc id links (links _ _ e) (right.reverse symm)
      ⟨inside.2,by simp only [id]; omega⟩ (by simp only [id]; omega)
    simp only [id] at h
    rcases h with h|h
    · exact apart i (h.symm ▸ hu) hi
    · exact apart i (h.symm ▸ hv) hi

/-- The values rise to the peak along both arcs. Number zero is the
minimum, and the decreasing clause does not use the wraparound step. -/
structure Profile (peak : ℕ) (q : ℕ → ℝ) : Prop where
  up : ∀ i j, i ≤ j → j ≤ peak → q i ≤ q j
  down : ∀ i j, peak ≤ i → i ≤ j → q j ≤ q i
  root : ∀ i, q 0 ≤ q i

/-- For ordering within each arc, assign zero to the left and the peak
to the right. Center points will later be shown to avoid both. -/
def side (peak i : ℕ) : Bool := decide (i < peak)

/-- Alternating observations taken on either arc contradict separation. -/
theorem interlace (nc : Noncrossing link) (symm : ∀ i j, E i j → E j i)
    (links : ∀ i j, E i j → link i j)
    (apart : ∀ i, P i → Q i → False) (p : Joined E P) (r : Joined E Q)
    (mono : Profile peak q) {a b c d : ℕ}
    (pa : P a) (qb : Q b) (pc : P c) (qd : Q d)
    (s : Bool) (sa : side peak a = s) (sb : side peak b = s)
    (sc : side peak c = s) (sd : side peak d = s)
    (ab : q a < q b) (bc : q b < q c) (cd : q c < q d) : False := by
  cases s <;> simp only [side,decide_eq_true_eq,decide_eq_false_iff_not,not_lt] at sa sb sc sd
  · exact alternate nc symm links (fun i hi hj => apart i hj hi)
      (r d b qd qb) (p c a pc pa)
      (lt_of_not_ge fun h => cd.not_ge (mono.down _ _ sc h))
      (lt_of_not_ge fun h => bc.not_ge (mono.down _ _ sb h))
      (lt_of_not_ge fun h => ab.not_ge (mono.down _ _ sa h))
  · exact alternate nc symm links apart (p a c pa pc) (r b d qb qd)
      (lt_of_not_ge fun h => ab.not_ge (mono.up _ _ h sa.le))
      (lt_of_not_ge fun h => bc.not_ge (mono.up _ _ h sb.le))
      (lt_of_not_ge fun h => cd.not_ge (mono.up _ _ h sc.le))

/-- A whole traversal confined to the indicated arc. -/
def Sweep (E : ℕ → ℕ → Prop) (peak : ℕ) (q : ℕ → ℝ) (P : ℕ → Prop)
    (s : Bool) (L H : ℝ) : Prop :=
  ∃ a b, Word E (fun i => P i ∧ side peak i = s) a b ∧ q a ≤ L ∧ H ≤ q b

/-- On the reference profile a switch has jump at most ε = 8η, where
η is the narrow-band width. An overlap wider than 4ε forces a shared
column. The profile interval can be chosen independently of the order
of the columns within each path. -/
theorem overlap (nc : Noncrossing link) (symm : ∀ i j, E i j → E j i)
    (links : ∀ i j, E i j → link i j)
    (apart : ∀ i, P i → Q i → False) (p : Joined E P) (r : Joined E Q)
    (mono : Profile peak q) {ε L H : ℝ} (nonneg : 0 ≤ ε)
    (jump : ∀ i j, E i j → q j - q i ≤ ε) (wide : 4 * ε < H - L)
    {s : Bool} (first : Sweep E peak q P s L H) (second : Sweep E peak q Q s L H) : False := by
  obtain ⟨a,b,left,la,hb⟩ := first
  obtain ⟨c,d,right,lc,hd⟩ := second
  obtain ⟨i,j,_,hj,e,lo,hi⟩ := right.exit (fun k => q k ≤ L + ε)
    (by linarith) (by linarith)
  obtain ⟨k,l,_,hl,f,lo',hi'⟩ := left.exit (fun k => q k ≤ L + 3 * ε)
    (by linarith) (by linarith)
  exact interlace nc symm links apart p r mono left.1.1 hj.1 hl.1 right.finish.1
    s left.1.2 hj.2 hl.2 right.finish.2
    (by linarith) (by linarith [jump i j e]) (by linarith [jump k l f])

#print axioms Packing.Word.reverse
#print axioms Packing.Word.join
#print axioms Packing.Word.weaken
#print axioms Packing.Word.stop
#print axioms alternate
#print axioms interlace
#print axioms overlap

end GNRS.Column.Separation.Ordered
