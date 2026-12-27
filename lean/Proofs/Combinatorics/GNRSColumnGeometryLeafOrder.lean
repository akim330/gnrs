import Proofs.Combinatorics.GNRSColumnGeometryBranch
import Proofs.Combinatorics.GNRSColumnGeometryRotation

/-!
# The leaf order induced by local rotations

Compare two columns at their unique fork. This is transitive because
the forks in a comparison chain are ancestors of the middle leaf and
are therefore comparable. The original vertex column can precede all
outward ports at the same vertex. It has no distinct mate.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root
open SimpleGraph Problem Spin

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  (R : Root G l o) (D : Rotation G) {x y : V} {a b c : R.Index}

/-- Reserve zero for the extra leaf at the vertex itself. -/
def slot (x y : V) := if x = y then 0 else D.rank x y + 1

lemma slot_edge (e : G.Adj x y) : slot D x y = D.rank x y + 1 := by
  simp [slot,e.ne]

/-- All valid ports lie in the enlarged local order. -/
lemma port_mem (h : R.Ancestor x (R.base a)) : x = R.port x a ∨ G.Adj x (R.port x a) := by
  by_cases eq : x = R.base a
  · subst x
    rw [R.port_base]
    by_cases fixed : a = R.mate a
    · exact .inl (congrArg R.base fixed)
    exact .inr (R.tip_edge fixed).1
  obtain ⟨ne,p,_⟩ := R.port_child h eq
  have e := (R.step _ ne).1.symm
  rw [p] at e
  exact .inr e

lemma slot_inj (h : R.Fork a b x) :
    slot D x (R.port x a) ≠ slot D x (R.port x b) := by
  intro k
  rcases R.port_mem h.1 with ea | ea <;> rcases R.port_mem h.2.1 with eb | eb
  · exact h.2.2 (ea.symm.trans eb)
  · rw [slot_edge D eb] at k
    simp [slot, ← ea] at k
  · rw [slot_edge D ea] at k
    simp [slot, ← eb] at k
  · rw [slot_edge D ea, slot_edge D eb] at k
    exact h.2.2 (D.inj x ea eb (Nat.succ.inj k))

/-- Compare the exits at a common ancestor. -/
def Earlier (a b : R.Index) : Prop :=
  ∃ x, R.Ancestor x (R.base a) ∧ R.Ancestor x (R.base b) ∧
    slot D x (R.port x a) < slot D x (R.port x b)

lemma earlier_irrefl (a : R.Index) : ¬R.Earlier D a a := by
  rintro ⟨x,_,_,lt⟩
  exact (lt_irrefl _) lt

lemma earlier_total (ne : a ≠ b) : R.Earlier D a b ∨ R.Earlier D b a := by
  obtain ⟨x,h⟩ := R.fork_exists ne
  rcases (R.slot_inj D h).lt_or_gt with k | k
  · exact .inl ⟨x,h.1,h.2.1,k⟩
  · exact .inr ⟨x,h.2.1,h.1,k⟩

lemma earlier_trans (ab : R.Earlier D a b) (bc : R.Earlier D b c) : R.Earlier D a c := by
  obtain ⟨x,xa,xb,hx⟩ := ab
  obtain ⟨y,yb,yc,hy⟩ := bc
  by_cases eq : x = y
  · subst y
    exact ⟨x,xa,yc,hx.trans hy⟩
  rcases R.comparable xb yb with anc | anc
  · rw [R.port_shared anc eq yb yc] at hx
    exact ⟨x,xa,R.trans anc yc,hx⟩
  · rw [R.port_shared anc (Ne.symm eq) xb xa] at hy
    exact ⟨y,R.trans anc xa,yc,hy⟩

/-- A leaf outside the descendants of x compares the same way with
all of its descendants. -/
lemma earlier_block (ha : R.Ancestor x (R.base a)) (hc : R.Ancestor x (R.base c))
    (ab : R.Earlier D a b) (bc : R.Earlier D b c) : R.Ancestor x (R.base b) := by
  obtain ⟨y,ya,yb,k⟩ := ab
  by_cases eq : y = x
  · exact eq ▸ yb
  rcases R.comparable ha ya with h | h
  · exact R.trans h yb
  rw [R.port_shared h eq ha hc] at k
  exact (R.earlier_irrefl D c (R.earlier_trans D ⟨y,R.trans h hc,yb,k⟩ bc)).elim

/-- Number by the cardinality of the strict initial segment. -/
def leafRank (a : R.Index) := {b : R.Index | R.Earlier D b a}.ncard

lemma leaf_lt (ab : R.Earlier D a b) : R.leafRank D a < R.leafRank D b := by
  refine Set.ncard_lt_ncard ?_
  refine ⟨fun _ h => R.earlier_trans D h ab, ?_⟩
  exact fun inv => R.earlier_irrefl D a (inv ab)

lemma leaf_inj : Function.Injective (R.leafRank D) := by
  intro a b k
  by_contra ne
  rcases R.earlier_total D ne with h | h
  · exact (R.leaf_lt D h).ne k
  · exact (R.leaf_lt D h).ne k.symm

lemma earlier_of_lt (ab : R.leafRank D a < R.leafRank D b) : R.Earlier D a b := by
  exact (R.earlier_total D (ne_of_apply_ne _ ab.ne)).resolve_right
    (fun h => ab.not_ge (R.leaf_lt D h).le)

lemma leaf_block (ha : R.Ancestor x (R.base a)) (hc : R.Ancestor x (R.base c))
    (ab : R.leafRank D a < R.leafRank D b) (bc : R.leafRank D b < R.leafRank D c) :
    R.Ancestor x (R.base b) :=
  R.earlier_block D ha hc (R.earlier_of_lt D ab) (R.earlier_of_lt D bc)

/-- For two arms the slot comparison agrees with the comparison
of the actual edges at the fork. -/
lemma leaf_sign (ha : a ≠ R.mate a) (hb : b ≠ R.mate b) (h : R.Fork a b x) :
    sign (R.leafRank D a) (R.leafRank D b) = sign (D.rank x (R.port x a)) (D.rank x (R.port x b)) := by
  have sa := slot_edge D (R.port_edge h.1 ha).1
  have sb := slot_edge D (R.port_edge h.2.1 hb).1
  rcases (R.slot_inj D h).lt_or_gt with k | k
  · rw [sign_lt (R.leaf_lt D ⟨x,h.1,h.2.1,k⟩), sign_lt (by omega)]
  · rw [sign_gt (R.leaf_lt D ⟨x,h.2.1,h.1,k⟩), sign_gt (by omega)]

#print axioms slot_edge
#print axioms port_mem
#print axioms slot_inj
#print axioms earlier_irrefl
#print axioms earlier_total
#print axioms earlier_trans
#print axioms earlier_block
#print axioms leaf_lt
#print axioms leaf_inj
#print axioms earlier_of_lt
#print axioms leaf_block
#print axioms leaf_sign

end GNRS.Column.Root
