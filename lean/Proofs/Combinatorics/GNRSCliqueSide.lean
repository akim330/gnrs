import Proofs.Combinatorics.GNRSRealSuppression

/-!
# Complete minors across a separation

A branch meeting the retained side keeps each of its vertices there.
Replace every omitted vertex by a point of the same branch in the
joining set. Such a point exists by walking to the retained side.
Any new adjacency between distinct images uses a clique edge. This
also handles deletions of some or all of the joining edges in §12
of `Papers/gnrs-article.tex`.
-/

noncomputable section
namespace GNRS.Problem
open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {L R B : Set V}

/-- No edge can go between the two exclusive sides. Isolated vertices
outside both sets are allowed. -/
def EdgeCover (G : SimpleGraph V) (L R : Set V) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R)

lemma EdgeCover.swap (s : EdgeCover G L R) : EdgeCover G R L :=
  fun _ _ e => (s e).symm

/-- Stop on first reaching the retained side. The edge into it
certifies that the encountered vertex lies on the other side too. -/
lemma EdgeCover.first_meeting (s : EdgeCover G L R) {x y : B}
    (p : (G.induce B).Walk x y) (hx : x.val ∉ L) (hy : y.val ∈ L) :
    ∃ z : L, z.val ∈ B ∧ z.val ∈ R := by
  induction p with
  | nil => exact (hx hy).elim
  | @cons a b c e p ih =>
    by_cases h : b.val ∈ L
    · rcases s (show G.Adj a.val b.val from e) with hl | hr
      · exact (hx hl.1).elim
      · exact ⟨⟨b.val, h⟩, b.property, hr.2⟩
    · exact ih h hy

lemma EdgeCover.represent (s : EdgeCover G L R) (hc : (G.induce B).Connected)
    (meet : ∃ x ∈ B, x ∈ L) (x : B) :
    ∃ z : L, z.val ∈ B ∧ (z.val = x.val ∨ (x.val ∉ L ∧ z.val ∈ R)) := by
  by_cases h : x.val ∈ L
  · exact ⟨⟨_,h⟩, x.property, .inl rfl⟩
  obtain ⟨v, hv, hv'⟩ := meet
  obtain ⟨p⟩ := hc.preconnected x ⟨v, hv⟩
  obtain ⟨z, hz, hr⟩ := s.first_meeting p h hv'
  exact ⟨z, hz, .inr ⟨h, hr⟩⟩

/-- Restrict a minor model to one side of a separation completed
at the overlap. The target graph can have any further vertices. -/
theorem EdgeCover.model {U : Type*} {H : SimpleGraph U} {F : SimpleGraph W}
    (s : EdgeCover G L R) (B : U → Set V)
    (hc : ∀ i, (G.induce (B i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ht : ∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)
    (meet : ∀ i, ∃ x ∈ B i, x ∈ L) (f : L → W) (inj : Function.Injective f)
    (edges : ∀ x y : L, f x ≠ f y → G.Adj x.val y.val ∨ (x.val ∈ R ∧ y.val ∈ R) →
      F.Adj (f x) (f y)) : Minor H F := by
  choose p mem hp using fun i => s.represent (hc i) (meet i)
  apply minor_of_images B hc ht (fun i x => f (p i x))
  · intro i j hij x y h
    have e := mem i x
    rw [inj h] at e
    exact Set.disjoint_left.mp (hd i j hij) e (mem j y)
  · intro i j x y e ne
    apply edges _ _ ne
    rcases hp i x with hx | ⟨hx, hx'⟩
    · rcases hp j y with hy | ⟨hy, hy'⟩
      · exact .inl (by rw [hx, hy]; exact e)
      · exact .inr ⟨hx.symm ▸ ((s e).resolve_left (fun h => hy h.2)).1, hy'⟩
    · rcases hp j y with hy | ⟨hy, hy'⟩
      · exact .inr ⟨hx', hy.symm ▸ ((s e).resolve_left (fun h => hx h.1)).2⟩
      · exact .inr ⟨hx', hy'⟩

/-- A clique with at least two branches has no isolated branch.
Thus a side meeting every branch can be chosen using just edge
coverage, even when the graph includes unused vertices. -/
theorem EdgeCover.clique_side {r : ℕ} (s : EdgeCover G L R) (hr : 2 ≤ r)
    (B : Fin r → Set V)
    (ht : ∀ i j, (⊤ : SimpleGraph (Fin r)).Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) :
    (∀ i, ∃ x ∈ B i, x ∈ L) ∨ (∀ i, ∃ x ∈ B i, x ∈ R) := by
  classical
  by_cases h : ∀ i, ∃ x ∈ B i, x ∈ L
  · exact .inl h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have meet (j : Fin r) (ne : i ≠ j) :
      (∃ x ∈ B i, x ∈ R) ∧ (∃ y ∈ B j, y ∈ R) := by
    obtain ⟨x, hx, y, hy, e⟩ := ht i j ((top_adj _ _).mpr ne)
    obtain ⟨u, v⟩ := (s e).resolve_left (fun hh => hi x hx hh.1)
    exact ⟨⟨x,hx,u⟩, ⟨y,hy,v⟩⟩
  right
  intro j
  by_cases he : i = j
  · subst j
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
    obtain ⟨j, hj⟩ := exists_ne i
    exact (meet j hj.symm).1
  exact (meet j he).2

#print axioms EdgeCover.swap
#print axioms EdgeCover.first_meeting
#print axioms EdgeCover.represent
#print axioms EdgeCover.model
#print axioms EdgeCover.clique_side

end GNRS.Problem
