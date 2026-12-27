import Proofs.Combinatorics.GNRSEarArcs

/-!
# A local disk behind a protecting set

Inside Z the local graph agrees with the original one. All first exits
from Z go to F. Every vertex in F can reach the complementary arc Y
within F. This is enough to choose a stable splitting path that stays
inside Z and avoids the spanning buffers.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I : Type*} {G H : SimpleGraph V} {S Z F K X A : Set V}
  {w : Arcs V} {L P : List V} {T : I → Set V}

/-- The local disk and its interface with the ambient graph. -/
structure Gate (G : SimpleGraph V) (S : Set V) (L : List V) (w : Arcs V)
    (Z : Set V) (H : SimpleGraph V) (K F : Set V) : Prop where
  nd : L.Nodup
  old : L ~r w.rim w.O
  rim : nodes L ⊆ S
  frame : Frame H K (w.rim w.Y)
  inner : w.W ≠ []
  center : nodes w.core ⊆ Z
  contacts : nodes w.O ∩ Z ⊆ nodes w.Y
  sub : Z ⊆ K
  ambient : K ⊆ S
  guard : F ⊆ K \ Z
  access : Access H F (nodes w.Y)
  kept : ∀ u ∈ Z, ∀ v ∈ S, G.Adj u v → v ∈ K
  same : ∀ u ∈ Z, ∀ v ∈ K, G.Adj u v ↔ H.Adj u v
  exit : ∀ u ∈ Z, ∀ v ∈ K, H.Adj u v → v ∉ Z → v ∈ F

/-- The initial connection and the other paths retained during
minimization of the stable splitting path. -/
structure Seed (G : SimpleGraph V) (w : Arcs V) (Z : Set V)
    (X : Set V) (T : I → Set V) : Prop where
  sub : X ⊆ Z
  conn : (G.induce X).Connected
  left : w.a ∈ X
  right : w.c ∈ X
  inside : Disjoint X (nodes w.W ∪ nodes (w.band w.Y))
  buffers : Buffers G T
  spans : w.Spans T
  near : ∀ i, T i ⊆ Z
  apart : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  off : ∀ i, Disjoint X (T i)

namespace Gate

variable (g : Gate G S L w Z H K F)
include g

lemma carry (s : A ⊆ Z) (c : (G.induce A).Connected) : (H.induce A).Connected :=
  c.mono fun u v e => (g.same _ (s u.property) _ (g.sub (s v.property))).mp e

lemma stay {x : V} (s : A ⊆ K) (c : (H.induce A).Connected) (hx : x ∈ A)
    (zx : x ∈ Z) (off : Disjoint A F) : A ⊆ Z := by
  intro y hy
  apply propagate c hx zx _ hy
  intro u _ v hv e zu
  exact by_contra fun out => Set.disjoint_left.mp off hv (g.exit _ zu _ (s hv) e out)

omit g in
lemma outer (seed : Seed G w Z X T) [Nonempty I] (R : List V) : w.band R ≠ [] := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨x,_,ax⟩ := (seed.spans i).1
  have m : x ∈ w.band R := w.flank R (.inl ax)
  exact List.ne_nil_of_mem m

/-- Treat the buffers and F as additional terminals during path
selection. At the end, each additional terminal reaches an old one
inside its own set, without visiting the path. -/
theorem choose [Finite V] [Nonempty I] (seed : Seed G w Z X T) :
    ∃ P, Slice H K w.a w.c w.W (w.band w.Y) P ∧
      nodes P ⊆ Z ∧ Disjoint (nodes P) F ∧ ∀ i, Disjoint (nodes P) (T i) := by
  let R := nodes w.W ∪ nodes (w.band w.Y)
  let Q := R ∪ (F ∪ ⋃ i, T i)
  have part : nodes (w.rim w.Y) ⊆ insert w.a (insert w.c Q) :=
    (w.full _).trans (Set.insert_subset_insert (Set.insert_subset_insert subset_union_left))
  have start : X ⊆ K \ Q := by
    intro x hx
    refine ⟨g.sub (seed.sub hx),?_⟩
    rintro (r|f|t)
    · exact Set.disjoint_left.mp seed.inside hx r
    · exact (g.guard f).2 (seed.sub hx)
    obtain ⟨i,ti⟩ := Set.mem_iUnion.mp t
    exact Set.disjoint_left.mp (seed.off i) hx ti
  obtain ⟨P,p,s,access⟩ := stable g.frame.robust part
    (Via.along (g.carry seed.sub seed.conn) start seed.left seed.right)
  have off : Disjoint (nodes P) F :=
    Set.disjoint_left.mpr (fun _ v u => (s v).2 (.inr (.inl u)))
  have away (i) : Disjoint (nodes P) (T i) :=
    Set.disjoint_left.mpr (fun _ v u => (s v).2 (.inr (.inr (Set.mem_iUnion.mpr ⟨i,u⟩))))
  refine ⟨P,⟨g.frame,g.inner,outer seed _,p,fun _ u =>
      ⟨(s u).1,fun v => (s u).2 (.inl v)⟩,?_⟩,
    g.stay (s.trans sdiff_subset) p.conn p.start (g.center w.first) off,off,away⟩
  intro x hx
  obtain ⟨u,hu,via⟩ := access x hx
  rcases hu with r|f|t
  · exact ⟨u,r,via⟩
  · obtain ⟨y,hy,leg⟩ := g.access _ f
    have sub : F ⊆ K \ nodes P := fun _ v => ⟨(g.guard v).1,Set.disjoint_right.mp off v⟩
    exact ⟨y,.inr (List.mem_append_left _ (List.mem_append_right _ hy)),via.trans (leg.mono sub)⟩
  obtain ⟨i,ti⟩ := Set.mem_iUnion.mp t
  obtain ⟨y,ty,ay⟩ := (seed.spans i).1
  have sub : T i ⊆ K \ nodes P :=
    fun _ v => ⟨g.sub (seed.near _ v),Set.disjoint_right.mp (away i) v⟩
  exact ⟨y,.inr (w.flank _ (.inl ay)),via.trans
    (Via.along (g.carry (seed.near i) (seed.buffers i)) sub ti ty)⟩

end Gate

#print axioms Gate
#print axioms Seed
#print axioms Gate.carry
#print axioms Gate.stay
#print axioms Gate.outer
#print axioms Gate.choose
end GNRS.Ear
