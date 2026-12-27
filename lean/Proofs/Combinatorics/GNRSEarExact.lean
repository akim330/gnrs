import Proofs.Combinatorics.GNRSEarMinimal

/-!
# Simple paths in private reserves and insertion of new chords

Choose a minimum reserve for each path, so every vertex belongs to
the simple path between its ends. The insertion lemmas implement one
or two simultaneous replacements, keeping the other reserves fixed.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Set

variable {V I : Type*} {G : SimpleGraph V} {S A B D : Set V} {n k : ℕ} {f : Fin n → V}
  {M : Bend.Family n} {p q : Bend.Chord n} {U : Bend.Chord n → Set V}
  {T : I → Set V}

lemma Route.shrink (r : Route G S f p A) (s : B ⊆ A) (c : (G.induce B).Connected)
    (ends : ∀ i ∈ p, f i ∈ B) : Route G S f p B :=
  ⟨s.trans r.sub,c,fun i => ⟨fun h => (r.ends i).mp (s h),ends i⟩⟩

/-- The line can be oriented from either endpoint. -/
structure Exact (G : SimpleGraph V) (S : Set V) (f : Fin n → V)
    (M : Bend.Family n) (U : Bend.Chord n → Set V) : Prop extends Routes G S f M U where
  line : ∀ p ∈ M, ∀ i ∈ p, ∀ j ∈ p, i ≠ j →
    ∃ P, Disc.Line G (f i) (f j) P ∧ Disc.nodes P = U p

lemma Routes.exact [Finite V] (r : Routes G S f M U) (m : Bend.Matching M) :
    ∃ W, Exact G S f M W := by
  have choose_one (p) (hp : p ∈ M) :
      ∃ A ⊆ U p, Route G S f p A ∧
      ∀ B ⊆ A, Route G S f p B → A ⊆ B := by
    let L := {A | A ⊆ U p ∧ Route G S f p A}
    obtain ⟨A,⟨s,a⟩,best⟩ := Set.exists_min_image L Set.ncard (Set.toFinite _)
      ⟨U p,Subset.rfl,r.route _ hp⟩
    refine ⟨A,s,a,?_⟩
    intro B b t
    by_contra bad
    exact not_lt.mpr (best B ⟨b.trans s,t⟩) (ncard_lt_ncard ⟨b,bad⟩)
  choose! W w h best using choose_one
  refine ⟨W,⟨h, fun p hp q hq ne => (r.disjoint _ hp _ hq ne).mono (w _ hp) (w _ hq)⟩,?_⟩
  intro p hp i hi j hj ne
  obtain ⟨P,c,s⟩ := (h _ hp).line hi hj
  refine ⟨P,c,Set.Subset.antisymm s (best _ hp _ s ((h _ hp).shrink s c.conn ?_))⟩
  intro x hx
  rw [m.pair hp hi hj ne] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact c.start
  · exact c.finish

lemma Routes.add (r : Routes G S f M U) (a : Route G S f p A)
    (apart : ∀ q ∈ M, Disjoint A (U q)) :
    Routes G S f (insert p M) (Function.update U p A) := by
  constructor
  · intro q hq
    by_cases e : q = p
    · subst q; simpa using a
    rw [Function.update_of_ne e]
    exact r.route q ((Finset.mem_insert.mp hq).resolve_left e)
  intro s hs t ht ne
  by_cases e : s = p
  · subst s
    rw [Function.update_self,Function.update_of_ne ne.symm]
    exact apart t ((Finset.mem_insert.mp ht).resolve_left ne.symm)
  have sm := (Finset.mem_insert.mp hs).resolve_left e
  rw [Function.update_of_ne e]
  by_cases k : t = p
  · subst t
    rw [Function.update_self]
    exact (apart _ sm).symm
  rw [Function.update_of_ne k]
  exact r.disjoint s sm t ((Finset.mem_insert.mp ht).resolve_left k) ne

lemma Routes.two (r : Routes G S f M U) (a : Route G S f p A) (b : Route G S f q B)
    (sep : Disjoint A B) (apart : ∀ t ∈ M, Disjoint A (U t))
    (other : ∀ t ∈ M, Disjoint B (U t)) :
    ∃ W, Routes G S f (insert p (insert q M)) W := by
  refine ⟨_,(r.add b other).add a ?_⟩
  intro t ht
  by_cases e : t = q
  · subst t
    rw [Function.update_self]
    exact sep
  rw [Function.update_of_ne e]
  exact apart _ ((Finset.mem_insert.mp ht).resolve_left e)

/-- Pruning inside one old route preserves all the others. -/
lemma Routes.rest (r : Routes G S f M U) (hp : p ∈ M) (s : D ⊆ U p) :
    Routes (prune G T D) S f (M.erase p) U := by
  have old := r.mono (Finset.erase_subset p M)
  refine ⟨?_,old.disjoint⟩
  intro q hq
  have a := old.route q hq
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp hq
  have apart := (r.disjoint q m p hp ne).mono_right s
  exact ⟨a.sub,prune_connected (fun _ h => (Set.disjoint_left.mp apart h.1 h.2).elim)
    a.conn,a.ends⟩

#print axioms Route.shrink
#print axioms Exact
#print axioms Routes.exact
#print axioms Routes.add
#print axioms Routes.two
#print axioms Routes.rest
end GNRS.Ear
