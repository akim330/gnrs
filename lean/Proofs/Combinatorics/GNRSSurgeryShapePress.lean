import Proofs.Combinatorics.GNRSEarCompress
import Proofs.Combinatorics.GNRSDepthBiclique
import Proofs.Combinatorics.GNRSCylinderQuiet

/-!
# Compressing one active cell

The strip theorems do more than delete a bounded set W. They also drop
every piece of the cell with at most three attachments to the kept
vertices K, and complete its attachments to a clique. The disks and
the bars of a strip use these new edges. A surgery therefore replaces
the graph of the cell by `pressed`, and all later graphs of the cell
are subgraphs of that one.

A family of disjoint connected sets of the compressed graph is carried
back to the old cell by one map `lift`, common to all sets. It adds
only dropped vertices. Two disjoint sets cannot need the same dropped
piece, because that piece would have four attachments.

The surrounding graph changes as well. `Returns` is the only fact about
the old graph needed at the end of the process.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Steiner Set

section Local
variable {V : Type*} {E F P : SimpleGraph V} {T K J W X Z : Set V}

/-- Connected sets of F inside K are carried to connected sets of E
inside T. Disjointness is kept, and only dropped vertices are added,
that is vertices of T neither kept nor deleted. -/
structure Press (E F : SimpleGraph V) (T K W : Set V) where
  lift : Set V → Set V
  sub : K ⊆ T
  paid : W ⊆ T
  off : Disjoint K W
  keep : ∀ A ⊆ K, A ⊆ lift A
  extra : ∀ A ⊆ K, lift A ⊆ A ∪ ((T \ K) \ W)
  mono : ∀ A B, A ⊆ B → B ⊆ K → lift A ⊆ lift B
  conn : ∀ A ⊆ K, (F.induce A).Connected → (E.induce (lift A)).Connected
  apart : ∀ A ⊆ K, ∀ B ⊆ K, Disjoint A B → Disjoint (lift A) (lift B)

namespace Press

theorem inside (p : Press E F T K W) {A : Set V} (h : A ⊆ K) : p.lift A ⊆ T :=
  (p.extra A h).trans (union_subset (h.trans p.sub) (sdiff_subset.trans sdiff_subset))

/-- No kept vertex is added. -/
theorem kept (p : Press E F T K W) {A : Set V} (h : A ⊆ K) : p.lift A ∩ K = A := by
  apply Subset.antisymm
  · rintro x ⟨m,k⟩
    exact (p.extra A h m).resolve_right fun q => q.1.2 k
  exact fun x m => ⟨p.keep A h m,h m⟩

/-- Kept sets of the old cell stay disjoint from a lift, for example
the columns of the old channel. -/
theorem miss (p : Press E F T K W) {A C : Set V} (h : A ⊆ K) (c : C ⊆ K)
    (dis : Disjoint A C) : Disjoint (p.lift A) C := by
  apply Set.disjoint_left.mpr
  intro x m n
  exact Set.disjoint_left.mp dis ((p.kept h).subset ⟨m,c n⟩) n

/-- No deleted vertex is used. -/
theorem free (p : Press E F T K W) {A : Set V} (h : A ⊆ K) : Disjoint (p.lift A) W := by
  apply Set.disjoint_left.mpr
  intro x m w
  rcases p.extra A h m with a | b
  · exact Set.disjoint_left.mp p.off (h a) w
  exact b.2 w

/-- The lift avoids the old exceptional set, since every added vertex
lies on an edge of the old cell graph. -/
theorem clean (p : Press E F T K W) {A : Set V} (h : A ⊆ K)
    (c : (F.induce A).Connected) (dis : Disjoint A Z)
    (live : ∀ ⦃x y⦄, E.Adj x y → x ∉ Z) : Disjoint (p.lift A) Z := by
  apply Set.disjoint_left.mpr
  intro x m z
  obtain ⟨a,ha⟩ := inhabited c
  have ne : (⟨x,m⟩ : p.lift A) ≠ ⟨a,p.keep A h ha⟩ := by
    intro e
    have eq : x = a := congrArg Subtype.val e
    exact Set.disjoint_left.mp dis ha (eq ▸ z)
  have : Nontrivial (p.lift A) := ⟨_,_,ne⟩
  obtain ⟨y,e⟩ := (p.conn A h c).preconnected.exists_adj_of_nontrivial ⟨x,m⟩
  exact live e z

/-- Two successive compressions. -/
def trans (p : Press E F T K W) (q : Press F P K J X) : Press E P T J (W ∪ X) where
  lift A := p.lift (q.lift A)
  sub := q.sub.trans p.sub
  paid := union_subset p.paid (q.paid.trans p.sub)
  off := disjoint_union_right.mpr ⟨p.off.mono_left q.sub,q.off⟩
  keep A h := (q.keep A h).trans (p.keep _ (q.inside h))
  extra A h := by
    intro x m
    rcases p.extra _ (q.inside h) m with n | n
    · rcases q.extra A h n with a | b
      · exact .inl a
      exact .inr ⟨⟨p.sub b.1.1,b.1.2⟩,fun w =>
        w.elim (Set.disjoint_left.mp p.off b.1.1) b.2⟩
    exact .inr ⟨⟨n.1.1,fun j => n.1.2 (q.sub j)⟩,fun w =>
      w.elim n.2 fun u => n.1.2 (q.paid u)⟩
  mono A B h k := p.mono _ _ (q.mono A B h k) (q.inside k)
  conn A h c := p.conn _ (q.inside h) (q.conn A h c)
  apart A h B k d := p.apart _ (q.inside h) _ (q.inside k) (q.apart A h B k d)

/-- Fewer edges may be used, on the same kept set. -/
def less (p : Press E F T K W) (le : P ≤ F) : Press E P T K W where
  lift := p.lift
  sub := p.sub
  paid := p.paid
  off := p.off
  keep := p.keep
  extra := p.extra
  mono := p.mono
  conn A h c := p.conn A h (c.mono fun _ _ e => le e)
  apart := p.apart

end Press

/-- The graph of the cell T after deleting W and dropping all pieces
off K. Its edges between kept vertices are the old edges and the
completed attachments of the dropped pieces. -/
def pressed (E : SimpleGraph V) (T W K : Set V) : SimpleGraph V :=
  internal (torso (internal E (T \ W)) (T \ K)) K

/-- W is deleted from the cell, and every piece off K then has at
most three attachments. -/
structure Shrink (E : SimpleGraph V) (T W K : Set V) : Prop where
  paid : W ⊆ T
  sub : K ⊆ T
  off : Disjoint K W
  small : Small (internal E (T \ W)) T K

/-- A body of a torso edge consists of live vertices, because each of
them lies on an edge. -/
theorem body_live {S C : Set V} {x y : V} (b : Body (internal E S) x y C) : C ⊆ S := by
  intro z m
  obtain ⟨u,hu,e⟩ := b.left
  by_cases eq : z = u
  · exact eq ▸ e.2.2
  have ne : (⟨z,m⟩ : C) ≠ ⟨u,hu⟩ := fun h => eq (congrArg Subtype.val h)
  have : Nontrivial C := ⟨_,_,ne⟩
  obtain ⟨v,f⟩ := b.conn.preconnected.exists_adj_of_nontrivial ⟨z,m⟩
  exact f.2.1

/-- The lift given by adding the bodies of all used torso edges. -/
def Shrink.press [Finite V] (h : Shrink E T W K) :
    Press (internal E T) (pressed E T W K) T K W where
  lift := expand (internal E (T \ W)) (T \ K)
  sub := h.sub
  paid := h.paid
  off := h.off
  keep _ _ _ m := .inl m
  extra A _ := by
    rintro x (m | ⟨_,_,_,_,_,_,s,b,m⟩)
    · exact .inl m
    exact .inr ⟨s m,(body_live b m).2⟩
  mono A B sub _ := by
    rintro x (m | ⟨u,hu,v,hv,rest⟩)
    · exact .inl (sub m)
    exact .inr ⟨u,sub hu,v,sub hv,rest⟩
  conn A _ c := by
    have old : ((torso (internal E (T \ W)) (T \ K)).induce A).Connected :=
      c.mono (show (pressed E T W K).induce A ≤ _ from fun _ _ e => e.1)
    exact (expand_connected old).mono
      (show (internal E (T \ W)).induce _ ≤ (internal E T).induce _ from
        fun _ _ e => ⟨e.1,e.2.1.1,e.2.2.1⟩)
  apart A a B b dis := h.small.separate a b dis

/-- A genuine edge survives between kept vertices. -/
theorem Shrink.edge (h : Shrink E T W K) {x y : V} (hx : x ∈ K) (hy : y ∈ K)
    (e : E.Adj x y) : (pressed E T W K).Adj x y :=
  ⟨torso_edge _ ⟨e,⟨h.sub hx,Set.disjoint_left.mp h.off hx⟩,
    ⟨h.sub hy,Set.disjoint_left.mp h.off hy⟩⟩,hx,hy⟩

end Local

section Global
open Depth Depth.Surface
variable {V : Type*} {G H P : SimpleGraph V} {S S' S'' Z Z' : Set V}

/-- A central piece of the new graph H keeping S' gives one of the old
graph G keeping S, as soon as the bound a covers the deletions Z. -/
def Returns (G : SimpleGraph V) (S : Set V) (H : SimpleGraph V) (S' Z : Set V) : Prop :=
  ∀ ⦃a g p k : ℕ⦄, Z.ncard ≤ a → Central H S' a g p k → Central G S a g p k

theorem Returns.refl (G : SimpleGraph V) (sub : S ⊆ S') : Returns G S G S' Z :=
  fun _ _ _ _ _ c => c.restrict sub

/-- Several surgeries may follow each other. The deleted set grows. -/
theorem Returns.trans [Finite V] (u : Returns G S H S' Z) (v : Returns H S' P S'' Z')
    (sub : Z ⊆ Z') : Returns G S P S'' Z' :=
  fun _ _ _ _ le c => u ((ncard_le_ncard sub (toFinite _)).trans le) (v le c)

/-- The compression of all cells at once is of this kind. -/
theorem Returns.of_actual [Finite V] {d q : ℕ} {L : Fin q → List V}
    {A : Surface S (range L) d} {cell K : Fin q → Set V} {E : Fin q → SimpleGraph V}
    (h : System G Z A cell E) (t : Trimming L cell E K) :
    Returns G S (actual G (unionCells S K) Z) S Z := by
  intro a g p k le c
  exact (System.actual_compression h t le).restore (fun x m => .inl (.inl m))
    (Nat.add_le_add_left (le_max_left ..) a) c

end Global

#print axioms Press.kept
#print axioms Press.miss
#print axioms Press.free
#print axioms Press.clean
#print axioms Press.trans
#print axioms Shrink.press
#print axioms Shrink.edge
#print axioms Returns.trans
#print axioms Returns.of_actual
end GNRS.Tiles
