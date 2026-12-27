import Proofs.Combinatorics.GNRSChannelAnnulusBars
import Proofs.Combinatorics.GNRSChannelAnnulusAlong

/-!
# Joining two families of specified arms to private reserves

The selected arms occupy a band E of the society S. A connected
reserve may meet E only at the two roots allocated to it. Thus
the resulting bar intersects the band in exactly the two arms,
with their original lists preserved at the ends.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List

variable {V : Type*} {G : SimpleGraph V} {w : ℕ} {S E R : Set V}
  {u v x y : Fin w → V} {W : Fin w → Set V} {A B : Fin w → List V}

/-- The reserves have already been narrowed to the selected chords. -/
structure Across (G : SimpleGraph V) (S E : Set V) (u v : Fin w → V)
    (W : Fin w → Set V) : Prop where
  sub : ∀ i, W i ⊆ S
  conn : ∀ i, (G.induce (W i)).Connected
  first : ∀ i, u i ∈ W i
  last : ∀ i, v i ∈ W i
  clean : ∀ i, ∀ z ∈ W i, z ∈ E → z = u i ∨ z = v i
  apart : ∀ i j, i ≠ j → Disjoint (W i) (W j)

/-- One bank of arms, oriented from a root to its allocated pin. -/
structure Lanes (G : SimpleGraph V) (E R : Set V) (u x : Fin w → V)
    (A : Fin w → List V) : Prop where
  line : ∀ i, Line G (u i) (x i) (A i)
  sub : ∀ i, nodes (A i) ⊆ E
  pin : ∀ i, ∀ z ∈ A i, z ∈ R → z = x i
  apart : ∀ i j, i ≠ j → Disjoint (nodes (A i)) (nodes (A j))

/-- What was retained on an individual bar. -/
structure Trace (G : SimpleGraph V) (E W : Set V) (u v : V) (A B P : List V) : Prop where
  upper : A.reverse <+: P
  lower : B <:+ P
  on_band : nodes P ∩ E = nodes A ∪ nodes B
  core : ∃ Q, Line G u v Q ∧ nodes Q ⊆ W ∧ Q <:+: P ∧ nodes P = nodes A ∪ nodes Q ∪ nodes B

theorem Trace.sub {W : Set V} {u v : V} {A B P : List V}
    (h : Trace G E W u v A B P) :
    nodes P ⊆ nodes A ∪ nodes B ∪ W := by
  obtain ⟨Q,_,q,_,e⟩ := h.core
  rw [e]
  rintro z ((m|m)|m)
  · exact .inl (.inl m)
  · exact .inr (q m)
  exact .inl (.inr m)

namespace Across
variable (h : Across G S E u v W) (a : Lanes G E R u x A) (b : Lanes G E R v y B)
  (off : ∀ i j, Disjoint (nodes (A i)) (nodes (B j)))

include h a b off

private theorem single (i : Fin w) :
    ∃ P, Line G (x i) (y i) P ∧ Trace G E (W i) (u i) (v i) (A i) (B i) P := by
  obtain ⟨Q,q,sub⟩ := (Via.along (h.conn i) Subset.rfl (h.first i) (h.last i)).line
  have left : ∀ z ∈ (A i).reverse, z ∈ Q → z = u i := by
    intro z m t
    have zA := List.mem_reverse.mp m
    exact (h.clean i z (sub t) (a.sub i zA)).resolve_right fun e =>
      Set.disjoint_left.mp (off i i) zA (e.symm ▸ (b.line i).start)
  obtain ⟨L,l,ja,jq,eq⟩ := (a.line i).reverse.join q left
  rw [nodes_reverse] at eq
  have right : ∀ z ∈ L, z ∈ B i → z = v i := by
    intro z m t
    have zQ : z ∈ nodes Q := ((show z ∈ nodes (A i) ∪ nodes Q by rw [← eq]; exact m)
      ).resolve_left fun f => Set.disjoint_left.mp (off i i) f t
    exact (h.clean i z (sub zQ) (b.sub i t)).resolve_left fun e =>
      Set.disjoint_left.mp (off i i) (e.symm ▸ (a.line i).start) t
  obtain ⟨P,p,jl,jb,e⟩ := l.join (b.line i) right
  rw [eq] at e
  refine ⟨P,p,ja.trans jl,jb,?_,Q,q,sub,jq.isInfix.trans jl.isInfix,e⟩
  rw [e]
  ext z
  constructor
  · rintro ⟨(m|m)|m,f⟩
    · exact .inl m
    · rcases h.clean i z (sub m) f with rfl|rfl
      · exact .inl (a.line i).start
      exact .inr (b.line i).start
    exact .inr m
  rintro (m|m)
  · exact ⟨.inl (.inl m),a.sub i m⟩
  exact ⟨.inr m,b.sub i m⟩

/-- A simultaneous choice of bars preserving all prescribed arms. -/
theorem extend (es : E ⊆ S) (re : R ⊆ E) :
    ∃ P, Bars G S R x y P ∧
      ∀ i, Trace G E (W i) (u i) (v i) (A i) (B i) (P i) := by
  choose P line keep using h.single a b off
  have band (i) {z} (m : z ∈ nodes (P i)) (e : z ∈ E) :
      z ∈ nodes (A i) ∪ nodes (B i) := by
    rw [← (keep i).on_band]
    exact ⟨m,e⟩
  have old (i) {z} (m : z ∈ nodes (P i)) (e : z ∉ E) : z ∈ W i := by
    exact ((keep i).sub m).resolve_left fun h =>
      e (h.elim (fun t => a.sub i t) (fun t => b.sub i t))
  refine ⟨P,⟨line,?_,?_,?_⟩,keep⟩
  · intro i z m
    by_cases e : z ∈ E
    · exact es e
    exact h.sub i (old i m e)
  · intro i z m r
    exact (band i m (re r)).imp (fun t => a.pin i z t r) (fun t => b.pin i z t r)
  intro i j ne
  apply Set.disjoint_left.mpr
  intro z m t
  by_cases e : z ∈ E
  · rcases band i m e with l|l <;> rcases band j t e with r|r
    · exact Set.disjoint_left.mp (a.apart i j ne) l r
    · exact Set.disjoint_left.mp (off i j) l r
    · exact Set.disjoint_left.mp (off j i) r l
    exact Set.disjoint_left.mp (b.apart i j ne) l r
  exact Set.disjoint_left.mp (h.apart i j ne) (old i m e) (old j t e)

end Across

#print axioms Trace.sub
#print axioms Across.extend

end GNRS.Flat.Channel
