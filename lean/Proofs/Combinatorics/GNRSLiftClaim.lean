import Proofs.Combinatorics.GNRSDiscTorso
import Proofs.Combinatorics.GNRSMinorTrans

/-!
# One owner for every hole with at most three attachments

Suppose disjoint branches on the retained vertices form a minor
model in the completed torso. Reinstating a deleted component can
require realizing several torso edges simultaneously. A branch
requests that component for an internal link, or two adjacent
branch labels request it for a link between them.

Every two requests have a common label, since otherwise they need
four distinct attachment vertices. For a triangle-free target the
requests therefore all have a common label, by the elementary
Helly property of edges of a triangle-free graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Lift
open SimpleGraph Disc Set

variable {I V : Type*} {F : SimpleGraph I} {G H : SimpleGraph V}
  {D K C L S : Set V} {B : I → Set V} {i j k l : I} {x y z : V}

/-- A minor model supported in a specified subset of the host. -/
structure Model (F : SimpleGraph I) (H : SimpleGraph V) (K : Set V)
    (B : I → Set V) : Prop where
  inside : ∀ i, B i ⊆ K
  conn : ∀ i, (H.induce (B i)).Connected
  apart : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  edge : ∀ i j, F.Adj i j → Touch H (B i) (B j)

lemma Model.minor (M : Model F H K B) : Problem.Minor F H :=
  ⟨B,M.conn,M.apart,M.edge⟩

/-- A request on behalf of one or two labels. -/
def Request (F : SimpleGraph I) (B : I → Set V) (S : Set V) (i j : I) : Prop :=
  (i = j ∨ F.Adj i j) ∧ ∃ x ∈ S, x ∈ B i ∧ ∃ y ∈ S, y ∈ B j ∧ x ≠ y

lemma Request.symm (h : Request F B S i j) : Request F B S j i := by
  obtain ⟨a,x,u,v,y,w,r,ne⟩ := h
  exact ⟨a.imp Eq.symm Adj.symm,y,w,r,x,u,v,ne.symm⟩

lemma Model.different (M : Model F H K B) (ne : i ≠ j) (u : x ∈ B i) (v : y ∈ B j) :
    x ≠ y := fun e => Set.disjoint_left.mp (M.apart i j ne) (e ▸ u) v

/-- Two disjoint requests would need at least four ports. -/
lemma Model.inter [Finite V] (M : Model F H K B) (small : S.ncard ≤ 3)
    (a : Request F B S i j) (b : Request F B S k l) :
    i = k ∨ i = l ∨ j = k ∨ j = l := by
  by_contra! bad
  obtain ⟨_,x,hx,u,y,hy,v,xy⟩ := a
  obtain ⟨_,z,hz,r,t,ht,s,zt⟩ := b
  exact small.not_gt ((Set.three_lt_ncard_iff (Set.toFinite _)).mpr
    ⟨x,y,z,t,hx,hy,hz,ht,xy,M.different bad.1 u r,M.different bad.2.1 u s,
      M.different bad.2.2.1 v r,M.different bad.2.2.2 v s,zt⟩)

/-- One label met by every request. -/
def Covers (F : SimpleGraph I) (B : I → Set V) (S : Set V) (i : I) : Prop :=
  ∀ j k, Request F B S j k → i = j ∨ i = k

lemma Model.bypass [Finite V] (M : Model F H K B) (small : S.ncard ≤ 3)
    (a : Request F B S i j) (bad : ¬Covers F B S i) :
    ∃ k, Request F B S j k ∧ i ≠ j ∧ i ≠ k := by
  unfold Covers at bad
  push Not at bad
  obtain ⟨k,l,b,u,v⟩ := bad
  rcases M.inter small a b with e|e|e|e
  · exact (u e).elim
  · exact (v e).elim
  · subst k
    exact ⟨l,b,u,v⟩
  subst l
  exact ⟨k,b.symm,v,u⟩

/-- An uncovered edge would complete a triangle. This works also
when a request has two ends carrying the same label. -/
theorem Model.cover [Finite V] (M : Model F H K B) (small : S.ncard ≤ 3)
    (free : ∀ i j k, F.Adj i j → F.Adj j k → ¬ F.Adj k i)
    (a : Request F B S i j) : Covers F B S i ∨ Covers F B S j := by
  by_contra! bad
  obtain ⟨k,b,ij,ik⟩ := M.bypass small a bad.1
  obtain ⟨l,c,_,jl⟩ := M.bypass small a.symm bad.2
  rcases M.inter small b c with e|e|e|e
  · exact (ij e.symm).elim
  · exact (jl e).elim
  · exact (ik e.symm).elim
  subst l
  exact free i j k (a.1.resolve_left ij) (b.1.resolve_left jl) (c.1.resolve_left ik).symm


#print axioms Model
#print axioms Model.minor
#print axioms Request
#print axioms Request.symm
#print axioms Model.different
#print axioms Model.inter
#print axioms Covers
#print axioms Model.bypass
#print axioms Model.cover

end GNRS.Lift
