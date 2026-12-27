import Proofs.Combinatorics.GNRSEarCompress

/-!
# A smallest graph retaining a crooked transaction and the buffer paths

When attaching an ear we prescribe a family of disjoint connected
buffer regions. We keep their connectivity and minimize the ambient
edge set still admitting a crooked transaction of the given size.
Deleting the unprotected edges internal to a discarded segment then
gives a strict reduction whenever the segment leaves its first buffer.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Set

variable {V I : Type*} {G H : SimpleGraph V} {S A D : Set V} {n k : ℕ} {f : Fin n → V}
  {M : Bend.Family n} {p : Bend.Chord n} {U : Bend.Chord n → Set V}
  {T : I → Set V} {i : I} {x y : V}

lemma Route.graph (h : Route G S f p A) (sub : G ≤ H) : Route H S f p A :=
  ⟨h.sub,h.conn.mono (fun _ _ e => sub e),h.ends⟩

lemma Routes.graph (h : Routes G S f M U) (sub : G ≤ H) : Routes H S f M U :=
  ⟨fun p hp => (h.route p hp).graph sub,h.disjoint⟩

lemma Crooked.graph (h : Crooked G S f k) (sub : G ≤ H) : Crooked H S f k := by
  obtain ⟨M,U,c,s,r⟩ := h
  exact ⟨M,U,c,s,r.graph sub⟩

/-- Connectivity of every buffer is retained. -/
def Buffers (G : SimpleGraph V) (T : I → Set V) : Prop :=
  ∀ i, (G.induce (T i)).Connected

/-- Minimality by edge inclusion among graphs retaining all buffers
and admitting a crooked transaction of order k. -/
def Critical (G : SimpleGraph V) (S : Set V) (f : Fin n → V) (k : ℕ) (T : I → Set V) : Prop :=
  ∀ H ≤ G, Buffers H T → Crooked H S f k → G ≤ H

lemma Crooked.critical [Finite V] (h : Crooked G S f k) (b : Buffers G T) :
    ∃ H ≤ G, Buffers H T ∧ Crooked H S f k ∧ Critical H S f k T := by
  let F := {H : SimpleGraph V | H ≤ G ∧ Buffers H T ∧ Crooked H S f k}
  obtain ⟨H,⟨s,c,u⟩,best⟩ := Set.exists_min_image F (fun J => J.edgeSet.ncard)
    (Set.toFinite _) ⟨G,le_rfl,b,h⟩
  refine ⟨H,s,c,u,?_⟩
  intro J j t v
  by_contra bad
  exact not_lt.mpr (best J ⟨j.trans s,t,v⟩)
    (ncard_lt_ncard (edgeSet_strict_mono (lt_of_le_not_ge j bad)))

/-- Remove the edges internal to D unless they lie in one buffer. -/
def prune (G : SimpleGraph V) (T : I → Set V) (D : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ D → y ∈ D → ∃ i, x ∈ T i ∧ y ∈ T i)
  symm := by
    constructor
    rintro x y ⟨e,h⟩
    refine ⟨e.symm,?_⟩
    intro dy dx
    obtain ⟨i,a,b⟩ := h dx dy
    exact ⟨i,b,a⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma prune_le : prune G T D ≤ G := fun _ _ e => e.1

lemma buffer_edge (hx : x ∈ T i) (hy : y ∈ T i) (e : G.Adj x y) :
    (prune G T D).Adj x y := ⟨e,fun _ _ => ⟨i,hx,hy⟩⟩

lemma buffer_connected (sub : A ⊆ T i) (conn : (G.induce A).Connected) :
    ((prune G T D).induce A).Connected :=
  conn.mono fun u v e => buffer_edge (sub u.property) (sub v.property) e

lemma prune_connected (meet : (A ∩ D).Subsingleton) (conn : (G.induce A).Connected) :
    ((prune G T D).induce A).Connected := by
  refine conn.mono ?_
  intro u v e
  exact ⟨e,fun du dv => ((show G.Adj u.val v.val from e).ne
    (meet ⟨u.property,du⟩ ⟨v.property,dv⟩)).elim⟩

lemma Critical.leaves (h : Critical G S f k T) (b : Buffers G T)
    (apart : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (conn : (G.induce D).Connected)
    (dx : x ∈ D) (tx : x ∈ T i) (dy : y ∈ D) (ty : y ∉ T i) :
    ¬ Crooked (prune G T D) S f k := by
  intro crook
  have kept := h (prune G T D) prune_le
    (fun j => buffer_connected (i := j) Subset.rfl (b j)) crook
  apply ty
  apply Disc.propagate conn dx tx _ dy
  intro u du v dv e tu
  obtain ⟨j,hu,hv⟩ := (kept e).2 du dv
  have eq : i = j := by_contra fun n => Set.disjoint_left.mp (apart i j n) tu hu
  exact eq ▸ hv

#print axioms Route.graph
#print axioms Routes.graph
#print axioms Crooked.graph
#print axioms Crooked.critical
#print axioms prune_le
#print axioms buffer_edge
#print axioms buffer_connected
#print axioms prune_connected
#print axioms Critical.leaves
end GNRS.Ear
