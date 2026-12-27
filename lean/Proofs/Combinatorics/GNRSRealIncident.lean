import Proofs.Combinatorics.GNRSRealGaps

/-!
# Incidences at a marked interior point

A mark strictly inside an old edge can be incident only to gaps on
that edge. On either side there is at most one adjacent mark. These
are the facts needed to suppress the point in a minor model; neither
the metric nor connectivity is needed for this local argument.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (T : Tight G)
  {S : Finset T.Point} {v w : V} {t : ℝ}

/-- The neighboring mark immediately left of time `t`, if there is one. -/
def LeftOf (S : Finset T.Point) (e : G.Adj v w) (up : T.h v < T.h w) (t : ℝ)
    (x : S) : Prop :=
  ∃ s, 0 ≤ s ∧ s < t ∧ T.edge e up s = x.val ∧
    ∀ u ∈ Set.Ioo s t, T.edge e up u ∉ S

/-- The neighboring mark immediately right of time `t`. -/
def RightOf (S : Finset T.Point) (e : G.Adj v w) (up : T.h v < T.h w) (t : ℝ)
    (x : S) : Prop :=
  ∃ r, t < r ∧ r ≤ T.len v w ∧ T.edge e up r = x.val ∧
    ∀ u ∈ Set.Ioo t r, T.edge e up u ∉ S

variable {T} {x y z d : S} {e : G.Adj v w} {up : T.h v < T.h w}
  {ht : t ∈ Set.Ioo 0 (T.len v w)}

lemma LeftOf.unique (a : T.LeftOf S e up t x) (b : T.LeftOf S e up t y) : x = y := by
  obtain ⟨s, _, hs, hx, h⟩ := a
  obtain ⟨r, _, hr, hy, k⟩ := b
  rcases lt_trichotomy s r with h' | rfl | h'
  · exact (h r ⟨h', hr⟩ (hy.symm ▸ y.property)).elim
  · exact Subtype.ext (hx.symm.trans hy)
  · exact (k s ⟨h', hs⟩ (hx.symm ▸ x.property)).elim

lemma RightOf.unique (a : T.RightOf S e up t x) (b : T.RightOf S e up t y) : x = y := by
  obtain ⟨s, hs, _, hx, h⟩ := a
  obtain ⟨r, hr, _, hy, k⟩ := b
  rcases lt_trichotomy s r with h' | rfl | h'
  · exact (k s ⟨hs, h'⟩ (hx.symm ▸ x.property)).elim
  · exact Subtype.ext (hx.symm.trans hy)
  · exact (h r ⟨hr, h'⟩ (hy.symm ▸ y.property)).elim

/-- At an interior mark, the unique old chart identifies both endpoint
times of each incident gap. In particular every neighbor is on one of
the two sides. -/
lemma incident (hd : d.val = .inside v w e up t ht) (a : (T.subdivision S).Adj d x) :
    T.LeftOf S e up t x ∨ T.RightOf S e up t x := by
  rcases a with a | a
  · obtain ⟨⟨v', w', f, up', s, r, hs, hsr, hr, src, dst, free⟩⟩ := a
    have h := src.trans hd
    rcases hs.eq_or_lt with h' | h'
    · rw [T.edge_left f up' h'.ge] at h
      cases h
    rw [T.edge_inside f up' ⟨h', hsr.trans_le hr⟩] at h
    obtain ⟨rfl, rfl, rfl⟩ := Point.inside.inj h
    exact Or.inr ⟨r, hsr, hr, dst, free⟩
  · obtain ⟨⟨v', w', f, up', s, r, hs, hsr, hr, src, dst, free⟩⟩ := a
    have h := dst.trans hd
    rcases hr.eq_or_lt with h' | h'
    · rw [T.edge_right f up' h'.ge] at h
      cases h
    rw [T.edge_inside f up' ⟨hs.trans_lt hsr, h'⟩] at h
    obtain ⟨rfl, rfl, rfl⟩ := Point.inside.inj h
    exact Or.inl ⟨s, hs, hsr, src, free⟩

/-- Three proposed neighbors must repeat, because two lie on the same side. -/
lemma incident_degree (hd : d.val = .inside v w e up t ht)
    (a : (T.subdivision S).Adj d x) (b : (T.subdivision S).Adj d y)
    (c : (T.subdivision S).Adj d z) : x = y ∨ x = z ∨ y = z := by
  rcases incident hd a with h | h <;> rcases incident hd b with k | k
  · exact .inl (h.unique k)
  · rcases incident hd c with l | l
    · exact .inr (.inl (h.unique l))
    · exact .inr (.inr (k.unique l))
  · rcases incident hd c with l | l
    · exact .inr (.inr (k.unique l))
    · exact .inr (.inl (h.unique l))
  · exact .inl (h.unique k)

/-- Forget some marks without changing the locations of those retained. -/
def keep {R : Finset T.Point} (h : R ⊆ S) (a : R) : S := ⟨a.val, h a.property⟩

variable {R : Finset T.Point} (h : R ⊆ S) {a b : R}

/-- A gap between retained points can only lose potential internal marks. -/
lemma keep_gap (g : T.Gap S (keep h a) (keep h b)) : Nonempty (T.Gap R a b) :=
  ⟨⟨g.v, g.w, g.e, g.up, g.lo, g.hi, g.left, g.strict, g.right, g.src, g.dst,
    fun s hs hR => g.free s hs (h hR)⟩⟩

lemma keep_edge (g : (T.subdivision S).Adj (keep h a) (keep h b)) :
    (T.subdivision R).Adj a b :=
  g.imp (fun ⟨p⟩ => keep_gap h p) (fun ⟨p⟩ => keep_gap h p)

/-- With the central mark removed, the two neighboring intervals join
to make a single new edge. -/
lemma merge_gap (hd : d.val = .inside v w e up t ht) (gone : d.val ∉ R)
    (left : T.LeftOf S e up t (keep h a)) (right : T.RightOf S e up t (keep h b)) :
    Nonempty (T.Gap R a b) := by
  obtain ⟨s, hs, hst, h₁, hl⟩ := left
  obtain ⟨r, htr, hr, h₂, hu⟩ := right
  refine ⟨⟨v, w, e, up, s, r, hs, hst.trans htr, hr, h₁, h₂, ?_⟩⟩
  intro q hq hqR
  rcases lt_trichotomy q t with h' | rfl | h'
  · exact hl q ⟨hq.1, h'⟩ (h hqR)
  · rw [T.edge_inside e up ht, ← hd] at hqR
    exact gone hqR
  · exact hu q ⟨h', hq.2⟩ (h hqR)

/-- Distinct neighbors of the deleted point are on opposite sides. -/
lemma merge_edge (hd : d.val = .inside v w e up t ht) (gone : d.val ∉ R)
    (hne : a ≠ b) (ha : (T.subdivision S).Adj d (keep h a))
    (hb : (T.subdivision S).Adj d (keep h b)) : (T.subdivision R).Adj a b := by
  rcases incident hd ha with f | f <;> rcases incident hd hb with g | g
  · exact (hne (Subtype.ext (congrArg (fun x : S => x.val) (f.unique g)))).elim
  · exact Or.inl (merge_gap h hd gone f g)
  · exact Or.inr (merge_gap h hd gone g f)
  · exact (hne (Subtype.ext (congrArg (fun x : S => x.val) (f.unique g)))).elim

#print axioms LeftOf.unique
#print axioms RightOf.unique
#print axioms incident
#print axioms incident_degree
#print axioms keep_gap
#print axioms keep_edge
#print axioms merge_gap
#print axioms merge_edge

end GNRS.Trace.Tight
