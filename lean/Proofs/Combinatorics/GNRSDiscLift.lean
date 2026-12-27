import Proofs.Combinatorics.GNRSDiscTorso

/-!
# Lifting disjoint connections across a compression

A path using new torso edges can absorb all interiors witnessing its
edges. Two disjoint paths still have disjoint supports, since a common
expanded interior would give a connected piece with four attachments.
This argument also works for branch sets with many boundary contacts.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {D S U A B : Set V} {a b c d : V} {L : List V}

/-- A pair of disjoint connections with their ends in alternating order.
The actual test of the order occurs in Clear below. -/
def Pair (G : SimpleGraph V) (S : Set V) (a b c d : V) : Prop :=
  ∃ A B : Set V, A ⊆ S ∧ B ⊆ S ∧ (G.induce A).Connected ∧ (G.induce B).Connected ∧
    Disjoint A B ∧ a ∈ A ∧ c ∈ A ∧ b ∈ B ∧ d ∈ B

/-- The cyclically ordered list of prescribed contacts has no cross. -/
def Clear (G : SimpleGraph V) (S : Set V) (L : List V) : Prop :=
  ∀ ⦃a b c d⦄, [a,b,c,d] <+ L → ¬ Pair G S a b c d

/-- The vertices of a list, viewed as a set. -/
def nodes (L : List V) : Set V := {x | x ∈ L}

@[simp] lemma mem_nodes : a ∈ nodes L ↔ a ∈ L := Iff.rfl

/-- Expand all nonloop connections whose endpoints lie in A. -/
def expand (G : SimpleGraph V) (U A : Set V) : Set V :=
  A ∪ {z | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ C ⊆ U, Body G x y C ∧ z ∈ C}

lemma expand_sub (a : A ⊆ D) (u : U ⊆ D) : expand G U A ⊆ D := by
  rintro z (hz | ⟨_, _, _, _, _, _, sub, _, hz⟩)
  · exact a hz
  · exact u (sub hz)

lemma expand_body (G : SimpleGraph V) {C : Set V} (ha : a ∈ A) (hb : b ∈ A)
    (ne : a ≠ b) (s : C ⊆ U) (w : Body G a b C) : C ⊆ expand G U A :=
  fun _ hz => .inr ⟨a, ha, b, hb, ne, C, s, w, hz⟩

lemma expand_connected (c : ((torso G U).induce A).Connected) :
    (G.induce (expand G U A)).Connected := by
  obtain ⟨o, ho⟩ := inhabited c
  have reach : ∀ y ∈ A, Via G (expand G U A) o y := by
    intro y hy
    apply propagate c ho (Via.refl G (show o ∈ expand G U A from .inl ho)) _ hy
    intro u hu v hv e p
    rcases e.2 with uv | ⟨C, sub, w⟩
    · exact p.step (.inl hv) uv
    obtain ⟨i, hi, ui⟩ := w.left
    obtain ⟨j, hj, vj⟩ := w.right
    have t := expand_body G hu hv e.ne sub w
    exact ((p.step (t hi) ui).trans (Via.along w.conn t hi hj)).step (.inl hv) vj.symm
  apply Via.gather (show o ∈ expand G U A from .inl ho)
  rintro z (hz | ⟨x, hx, y, hy, ne, C, sub, w, hz⟩)
  · exact reach z hz
  obtain ⟨i, hi, xi⟩ := w.left
  have t := expand_body G hx hy ne sub w
  exact ((reach x hx).step (t hi) xi).trans (Via.along w.conn t hi hz)

variable [Finite V]

/-- An overlap of two expanded links would witness four distinct
neighbors of one connected off-set piece. -/
lemma Small.separate (small : Small G D S) (s : A ⊆ S) (t : B ⊆ S) (sep : Disjoint A B) :
    Disjoint (expand G (D \ S) A) (expand G (D \ S) B) := by
  rw [Set.disjoint_left] at *
  rintro z (hz | ⟨x, hx, y, hy, ne, C, sc, w, hz⟩)
    (kz | ⟨u, hu, v, hv, diff, E, se, q, kz⟩)
  · exact sep hz kz
  · exact (se kz).2 (s hz)
  · exact (sc hz).2 (t kz)
  have conn : (G.induce (C ∪ E)).Connected :=
    induce_union_connected w.conn.preconnected q.conn.preconnected ⟨z, hz, kz⟩
  obtain ⟨i, hi, xi⟩ := w.left
  obtain ⟨j, hj, yj⟩ := w.right
  obtain ⟨k, hk, uk⟩ := q.left
  obtain ⟨l, hl, vl⟩ := q.right
  apply (not_lt.mpr (small _ (union_subset sc se) conn))
  exact (Set.three_lt_ncard_iff (Set.toFinite _)).mpr ⟨x,y,u,v, ⟨s hx, i, .inl hi, xi⟩,
    ⟨s hy, j, .inl hj, yj⟩, ⟨t hu, k, .inr hk, uk⟩, ⟨t hv, l, .inr hl, vl⟩,
    ne, fun e => sep hx (e ▸ hu), fun e => sep hx (e ▸ hv),
    fun e => sep hy (e ▸ hu), fun e => sep hy (e ▸ hv), diff⟩

lemma Pair.lift (p : Pair (torso G (D \ S)) S a b c d)
    (s : S ⊆ D) (small : Small G D S) : Pair G D a b c d := by
  obtain ⟨A, B, ha, hb, ca, cb, sep, h1, h2, h3, h4⟩ := p
  exact ⟨_, _, expand_sub (ha.trans s) sdiff_subset, expand_sub (hb.trans s) sdiff_subset,
    expand_connected ca, expand_connected cb, small.separate ha hb sep,
    .inl h1, .inl h2, .inl h3, .inl h4⟩

/-- The compression step in the two disjoint paths theorem. -/
theorem Clear.compress (h : Clear G D L) (inside : nodes L ⊆ D) :
    ∃ S, nodes L ⊆ S ∧ S ⊆ D ∧ Small G D S ∧ Robust (torso G (D \ S)) S (nodes L) ∧
      Clear (torso G (D \ S)) S L := by
  obtain ⟨S, r, s, small, robust⟩ := Disc.compress G inside
  exact ⟨S, r, s, small, robust, fun _ _ _ _ order p => h order (p.lift s small)⟩

#print axioms mem_nodes
#print axioms expand_sub
#print axioms expand_body
#print axioms expand_connected
#print axioms Small.separate
#print axioms Pair.lift
#print axioms Clear.compress

end GNRS.Disc
