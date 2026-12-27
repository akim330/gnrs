module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Basic

/-!
# Endpoints of crooked transactions on a cyclic rim

The rim has its ordinary increasing order with wraparound. A transaction
has two cuts between rim positions, and each chord joins different banks.
A chord is peripheral precisely when some open arc between its ends has
no other marked point. The endpoint arguments here concern the results
labelled `crookeddeletions` and `crookedmcdonalds` in the section
"Excluding a crooked transaction" of Kawarabayashi, Thomas and Wollan.

A deletion can uncover a peripheral chord only when one end of the deleted
chord was the unique mark between its ends. One of the two bank cuts must
then touch that mark. Each cut has only two neighboring marks. This gives
the deletion bound and also identifies the possible failures of single
endpoint rerouting. All arguments below use just the circular order, so
the hypotheses about disjoint routes can be checked separately.
-/

@[expose] public section

namespace GNRS.Bend

variable {n : ℕ}

/-- An unordered chord is a two-element set. Its cardinality is required
by `Matching`, keeping operations such as insertion and erasure ordinary. -/
abbrev Chord (n : ℕ) := Finset (Fin n)

/-- An unordered collection of chords. -/
abbrev Family (n : ℕ) := Finset (Chord n)

/-- A marked point of the rim is an endpoint of some chord. -/
def Marked (M : Family n) (x : Fin n) : Prop := ∃ p ∈ M, x ∈ p

/-- The strictly open clockwise arc from `a` to `b` contains `x`.
This is the strict circular order induced by the linear order on `Fin n`. -/
def Between (a x b : Fin n) : Prop :=
  (a < x ∧ x < b) ∨ (x < b ∧ b < a) ∨ (b < a ∧ a < x)

/-- The cut immediately before `s` lies on the journey from `a` to `b`.
This half-open version includes the cut before `b`. -/
def Through (a s b : Fin n) : Prop := Between a s b ∨ (a ≠ b ∧ s = b)

/-- A chord crosses exactly one cut when traversed from `a` to `b`. -/
def Split (s t a b : Fin n) : Prop := Through a s b ↔ ¬ Through a t b

/-- Both endpoints of every chord exist and no point is used twice. -/
structure Matching (M : Family n) : Prop where
  two : ∀ p ∈ M, p.card = 2
  unique : ∀ ⦃p q⦄, p ∈ M → q ∈ M → ∀ ⦃x⦄, x ∈ p → x ∈ q → p = q

/-- With cuts at `s` and `t`, every member goes from one bank to the other. -/
def Banks (M : Family n) (s t : Fin n) : Prop :=
  ∀ p ∈ M, ∀ a ∈ p, ∀ b ∈ p, a ≠ b → Split s t a b

/-- The two complementary segments may be chosen by locating the two
cuts just before their first positions. Unused ports are unrestricted. -/
def Transaction (M : Family n) : Prop := ∃ s t, Banks M s t

/-- No chord has a side entirely empty of marked rim points. -/
def NoPeripheral (M : Family n) : Prop :=
  ∀ p ∈ M, ∀ a ∈ p, ∀ b ∈ p, a ≠ b → ∃ x, Marked M x ∧ Between a x b

/-- A matching which is a transaction with no peripheral member. -/
structure Crooked (M : Family n) : Prop extends Matching M where
  transaction : Transaction M
  nonperipheral : NoPeripheral M

/-- There is no mark strictly on this open arc. -/
def Gap (M : Family n) (a b : Fin n) : Prop :=
  ∀ x, Marked M x → ¬ Between a x b

variable {M N : Family n} {p q : Chord n} {a b c d s t u v w x y z : Fin n}

section Order

-- Elementary forms of strict circular order. `omega` checks these
-- using the underlying natural numbers, including the wraparound cases.
theorem Between.distinct (h : Between a x b) : a ≠ x ∧ x ≠ b ∧ a ≠ b := by
  unfold Between at h
  omega

theorem Between.rotate (h : Between a x b) : Between x b a := by
  unfold Between at *
  omega

theorem Between.exclude (h : Between a x b) : ¬ Between b x a := by
  unfold Between at *
  omega

theorem Between.left (h : Between a x b) (k : Between a y x) : Between a y b := by
  unfold Between at *
  omega

theorem Between.right (h : Between a x b) (k : Between x y b) : Between a y b := by
  unfold Between at *
  omega

theorem Between.part (_h : Between a x b) (k : Between a y b) (ne : y ≠ x) :
    Between a y x ∨ Between x y b := by
  unfold Between at *
  omega

theorem Through.reverse (hab : a ≠ b) : Through b s a ↔ ¬ Through a s b := by
  unfold Through Between
  omega

theorem Through.part (h : Through a s b) (k : Between a x b) :
    Through a s x ∨ Through x s b := by
  unfold Through Between at *
  omega

/-- A cut can slide along an arc with neither of the two tested
endpoints strictly inside. -/
theorem Through.slide (hs : Through a s b) (ht : Through a t b)
    (hc : ¬ Between a c b) (hd : ¬ Between a d b) :
    Through c s d ↔ Through c t d := by
  unfold Through Between at *
  omega

theorem Split.symm (h : Split s t a b) : Split t s a b := by
  unfold Split at *
  grind

theorem Split.reverse (h : Split s t a b) (hab : a ≠ b) : Split s t b a := by
  unfold Split
  rw [Through.reverse hab, Through.reverse hab]
  exact not_congr h

theorem Banks.symm (h : Banks M s t) : Banks M t s :=
  fun p hp a ha b hb ne => (h p hp a ha b hb ne).symm

theorem Banks.mono (h : Banks M s t) (sub : N ⊆ M) : Banks N s t :=
  fun p hp => h p (sub hp)

end Order

section Match

theorem Marked.mono (h : Marked M x) (sub : M ⊆ N) : Marked N x := by
  obtain ⟨p,hp,hx⟩ := h
  exact ⟨p,sub hp,hx⟩

theorem Marked.insert_iff :
    Marked (insert p M) x ↔ x ∈ p ∨ Marked M x := by
  simp [Marked]

theorem Marked.erase (h : Marked M x) (out : x ∉ p) :
    Marked (M.erase p) x := by
  obtain ⟨q,hq,hx⟩ := h
  exact ⟨q,Finset.mem_erase.mpr ⟨fun e => out (e ▸ hx), hq⟩,hx⟩

theorem Matching.pair (h : Matching M) (hp : p ∈ M)
    (ha : a ∈ p) (hb : b ∈ p) (ne : a ≠ b) : p = {a,b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  · rw [h.two _ hp,Finset.card_pair ne]

theorem Matching.other (h : Matching M) (hp : p ∈ M) (ha : a ∈ p) :
    ∃ b ∈ p, a ≠ b := by
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp (h.two _ hp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨y, by simp, ne⟩
  · exact ⟨x, by simp, ne.symm⟩

theorem Matching.mono (h : Matching M) (sub : N ⊆ M) : Matching N :=
  ⟨fun p hp => h.two p (sub hp),
   fun _ _ hp hq _ ha hb => h.unique (sub hp) (sub hq) ha hb⟩

theorem Matching.spare (h : Matching M) (hp : p ∈ M) (ha : a ∈ p) :
    ¬ Marked (M.erase p) a := by
  rintro ⟨q,hq,hx⟩
  obtain ⟨ne,hq⟩ := Finset.mem_erase.mp hq
  exact ne (h.unique hq hp hx ha)

/-- Add a chord at two unused ports. -/
theorem Matching.insert (h : Matching M) (ha : ¬ Marked M a)
    (hb : ¬ Marked M b) (ne : a ≠ b) : Matching (insert {a,b} M) := by
  have dis : ∀ p ∈ M, ∀ x ∈ p, x ∉ ({a,b} : Chord n) := by
    intro p hp x hx mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact ha ⟨p,hp,hx⟩
    · exact hb ⟨p,hp,hx⟩
  constructor
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.card_pair ne
    · exact h.two p hp
  intro p q hp hq x hx hy
  rcases Finset.mem_insert.mp hp with rfl | hp <;>
    rcases Finset.mem_insert.mp hq with rfl | hq
  · rfl
  · exact (dis q hq x hy hx).elim
  · exact (dis p hp x hx hy).elim
  exact h.unique hp hq hx hy

theorem Banks.insert (h : Banks M s t) (split : Split s t a b) :
    Banks (insert {a,b} M) s t := by
  intro p hp x hx y hy ne
  rcases Finset.mem_insert.mp hp with rfl | hp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (ne rfl).elim
    · exact split
    · exact split.reverse ne.symm
    · exact (ne rfl).elim
  exact h p hp x hx y hy ne

end Match

section Brackets

/-- The cut just before `s` falls between two consecutive marked points. -/
structure Window (M : Family n) (s a b : Fin n) : Prop where
  first : Marked M a
  last : Marked M b
  gap : Gap M a b
  cut : Through a s b

/-- The two marks adjacent to a given cut are unique. -/
theorem Window.unique (h : Window M s a b) (k : Window M s c d) :
    a = c ∧ b = d := by
  have left := h.cut
  have right := k.cut
  have b_out := k.gap _ h.last
  have d_out := h.gap _ k.last
  have e : b = d := by
    unfold Through Between at left right
    unfold Between at b_out d_out
    omega
  subst d
  have a_out := k.gap _ h.first
  have c_out := h.gap _ k.first
  refine ⟨?_,rfl⟩
  unfold Through Between at left right
  unfold Between at a_out c_out
  omega

/-- An endpoint which might obstruct rerouting is the unique mark
strictly between the endpoints of another chord. -/
structure Bracket (M : Family n) (x a b : Fin n) : Prop where
  chord : {a,b} ∈ M
  mid : Between a x b
  only : ∀ z, Marked M z → Between a z b → z = x

namespace Bracket

variable (B : Bracket M x a b)
include B

theorem leftMark : Marked M a := ⟨_,B.chord,by simp⟩

theorem rightMark : Marked M b := ⟨_,B.chord,by simp⟩

theorem leftGap : Gap M a x := by
  intro z hz azx
  exact azx.distinct.2.1 (B.only _ hz (B.mid.left azx))

theorem rightGap : Gap M x b := by
  intro z hz xzb
  exact xzb.distinct.1 (B.only _ hz (B.mid.right xzb)).symm

theorem apart : x ∉ ({a,b} : Chord n) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact not_or.mpr ⟨B.mid.distinct.1.symm,B.mid.distinct.2.1⟩

theorem cut (banks : Banks M s t) : Through a s b ∨ Through a t b := by
  have h := banks _ B.chord a (by simp) b (by simp) B.mid.distinct.2.2
  unfold Split at h
  grind

theorem touch (hx : Marked M x) (hs : Through a s b) :
    Window M s a x ∨ Window M s x b := by
  rcases hs.part B.mid with h | h
  · exact .inl ⟨B.leftMark,hx,B.leftGap,h⟩
  exact .inr ⟨hx,B.rightMark,B.rightGap,h⟩

/-- Two different bracketed marks at the same cut are neighbors.
In particular the second is an endpoint of the first bracket. -/
theorem overlap (hx : Marked M x) (D : Bracket M y c d) (hy : Marked M y)
    (hs : Through a s b) (ks : Through c s d) (ne : x ≠ y) :
    y ∈ ({a,b} : Chord n) := by
  rcases B.touch hx hs with h | h <;> rcases D.touch hy ks with k | k
  · exact (ne (h.unique k).2).elim
  · exact Finset.mem_insert.mpr (.inl (h.unique k).1.symm)
  · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (h.unique k).2.symm))
  exact (ne (h.unique k).1).elim

/-- The two ends of the same chord cannot be bracketed at the same cut. -/
theorem separate (h : Matching M) (hp : p ∈ M) (hx : x ∈ p) (hy : y ∈ p)
    (ne : x ≠ y) (D : Bracket M y c d) (hs : Through a s b) :
    ¬ Through c s d := by
  intro ks
  have m := B.overlap ⟨p,hp,hx⟩ D ⟨p,hp,hy⟩ hs ks ne
  exact B.apart ((h.unique hp B.chord hy m) ▸ hx)

end Bracket

/-- At most two chords can be bracketed at a given cut. -/
private theorem coverCut (h : Matching M) (s : Fin n) :
    ∃ p q : Chord n, ∀ r ∈ M, ∀ x ∈ r, ∀ a b, Bracket M x a b →
      Through a s b → r = p ∨ r = q := by
  by_cases ex : ∃ a b, Window M s a b
  · obtain ⟨a,b,H⟩ := ex
    obtain ⟨p,hp,ha⟩ := H.first
    obtain ⟨q,hq,hb⟩ := H.last
    refine ⟨p,q,?_⟩
    intro r hr x hx c d B hs
    rcases B.touch ⟨r,hr,hx⟩ hs with k | k
    · exact .inr (h.unique hr hq hx ((H.unique k).2 ▸ hb))
    exact .inl (h.unique hr hp hx ((H.unique k).1 ▸ ha))
  refine ⟨∅,∅,?_⟩
  intro r hr x hx c d B hs
  rcases B.touch ⟨r,hr,hx⟩ hs with k | k
  · exact (ex ⟨_,_,k⟩).elim
  exact (ex ⟨_,_,k⟩).elim

end Brackets

section Deletion

/-- If deletion clears an arc of a remaining chord, the old marks
there were all on the deleted chord, and at most one was there.
Otherwise a whole side of that deleted chord was already empty. -/
theorem Crooked.bracket (h : Crooked M) (hp : p ∈ M) (hq : q ∈ M)
    (ha : a ∈ q) (hb : b ∈ q) (ne : a ≠ b) (gap : Gap (M.erase p) a b) :
    ∃ x ∈ p, Bracket M x a b := by
  have lost : ∀ z, Marked M z → Between a z b → z ∈ p := by
    intro z hz azb
    by_contra out
    exact gap _ (hz.erase out) azb
  obtain ⟨x,hx,axb⟩ := h.nonperipheral q hq a ha b hb ne
  have xp := lost x hx axb
  refine ⟨x,xp,(h.toMatching.pair hq ha hb ne) ▸ hq,axb,?_⟩
  intro y hy ayb
  by_contra yx
  have yp := lost y hy ayb
  have ep := h.toMatching.pair hp xp yp (Ne.symm yx)
  have out : ∀ z, z ≠ x → z ≠ y → Marked M z → ¬ Between a z b := by
    intro z zx zy hz azb
    have m := lost z hz azb
    rw [ep] at m
    simp [zx,zy] at m
  rcases axb.part ayb yx with ayx | xyb
  · obtain ⟨z,hz,yzx⟩ := h.nonperipheral p hp y yp x xp yx
    exact out z yzx.distinct.2.1 yzx.distinct.1.symm hz (axb.left (ayx.right yzx))
  obtain ⟨z,hz,xzy⟩ := h.nonperipheral p hp x xp y yp (Ne.symm yx)
  exact out z xzy.distinct.1.symm xzy.distinct.2.1 hz (axb.right (xyb.left xzy))

/-- Endpoint version of KTW `crookeddeletions`. The two cuts can
obstruct at most four deletions in all. -/
theorem Crooked.erase (h : Crooked M) (h5 : 5 ≤ M.card) :
    ∃ p ∈ M, Crooked (M.erase p) := by
  obtain ⟨s,t,banks⟩ := h.transaction
  obtain ⟨a,b,coverS⟩ := coverCut h.toMatching s
  obtain ⟨c,d,coverT⟩ := coverCut h.toMatching t
  have small : ({a,b,c,d} : Family n).card < M.card :=
    lt_of_le_of_lt Finset.card_le_four h5
  obtain ⟨p,hp,out⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert, Finset.mem_singleton] at out
  have sub := Finset.erase_subset p M
  refine ⟨p,hp,h.toMatching.mono sub,⟨s,t,banks.mono sub⟩,?_⟩
  intro q hq u hu v hv ne
  by_contra fail
  have gap : Gap (M.erase p) u v := fun x hx mid => fail ⟨x,hx,mid⟩
  obtain ⟨x,hx,B⟩ := h.bracket hp (sub hq) hu hv ne gap
  rcases B.cut banks with hs | ht
  · rcases coverS p hp x hx u v B hs with e | e
    · exact out (.inl e)
    exact out (.inr (.inl e))
  exact out (.inr (.inr (coverT p hp x hx u v B ht)))
end Deletion

end GNRS.Bend
