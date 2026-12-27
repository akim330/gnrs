import Proofs.Combinatorics.GNRSStripEarlier

/-!
# The two sources of restoration paths

First use any vertex of the gate separator, if there is one.
Otherwise use the gap path certified by a vertex charged to the
first strip. In both cases the two sides receive routes in the
common host from a neighbor of the vertex to the gate rim.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G E H P P' : SimpleGraph V}
    {Z K R J S D X Y A B : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y z : V}

namespace ThreeCuts
variable {q r' t w p : ℕ} {f : Fin k → Fin n} {g : Fin k → Fin n'}
    {b : ThreeCuts E Z K R D₀ U a c q}
    {b' : ThreeCuts E Z J S D₁ T a' c' q}


namespace Division
variable (h : b.Division b' f g D)
include h

theorem allocation (dis : Disjoint K J) :
    ∃ A B, Allocation E (Z ∪ D) b.gate.core b'.gate.core A B := by
  obtain ⟨X,Y,cut,left,right,eq⟩ := h.cut
  exact ⟨_,_,b.gate.allocate b'.gate cut left right dis eq h.outside⟩

/-- The witness for a vertex of the second deletion already
lies in the intersection of the two gate societies. -/
theorem witness (G : SimpleGraph V) (m : z ∈ D) :
    ∃ P, Witness E G z (Z ∪ D) b.gate.society b'.gate.society
      (nodes (U.wheel a).rim) (nodes (T.wheel a').rim) P := by
  obtain ⟨x,hx,y,hy,Q,path,eq⟩ := h.test.path m
  have first := U.outgoing_sub b.large f hx
  have last := T.outgoing_sub b'.large g hy
  have alive : nodes Q ⊆ Zᶜ := fun _ p => propagate (P := fun v => v ∉ Z) path.conn
    path.start (Set.disjoint_left.mp b.gate.flat.clean (b.gate.rim first).1)
    (fun _ _ _ _ e _ => e.1.2.2) p
  have left : nodes Q ⊆ b.gate.society := fun _ p => propagate
    (P := fun t => t ∈ b.gate.society) path.conn path.start
    (b.gate.in_society first) (fun _ _ _ _ e _ => b.gate.before e.1.symm) p
  have right : nodes Q ⊆ b'.gate.society := fun _ p => propagate
    (P := fun t => t ∈ b'.gate.society) path.conn path.finish
    (b'.gate.in_society last) (fun _ _ _ _ e _ => b'.gate.before e.2.symm) p
  have gate {v} (seen : v ∈ nodes Q) (near : v ∈ b.gate.core ∪ b'.gate.core) :
      v ∈ (Z ∪ D)ᶜ := fun p =>
    Set.disjoint_right.mp h.outside (.inl near) (p.resolve_left (alive seen))
  have full : ((restore E G z).induce (nodes Q)).Connected := by
    apply path.conn.mono
    intro x y e
    change (b.gate.rest ⊓ b'.gate.rest).Adj x.val y.val at e
    exact Or.inl e.1.1.1
  refine ⟨nodes Q,.inr m,(eq.superset (Set.mem_singleton z)).1,?_,
    Set.subset_inter left right,full,
    ⟨x,path.start,x,first,Via.refl _ (gate path.start (.inl (b.gate.rim first)))⟩,
    ⟨y,path.finish,y,last,Via.refl _ (gate path.finish (.inr (b'.gate.rim last)))⟩⟩
  intro v seen
  exact or_iff_not_imp_left.mpr fun ne p =>
    ne (eq.subset ⟨seen,p.resolve_left (alive seen)⟩)

/-- Put both choices of restored vertex behind one statement. -/
theorem restored (dis : Disjoint K J)
    (left : (E.induce K).Connected) (right : (E.induce J).Connected)
    (early : D = ∅ → ∃ z x y P, Earlier E G z Z K J R S x y P) :
    ∃ z P, Witness E G z (Z ∪ D) b.gate.society b'.gate.society
      (nodes (U.wheel a).rim) (nodes (T.wheel a').rim) P := by
  rcases D.eq_empty_or_nonempty with e|⟨z,m⟩
  · obtain ⟨z,x,y,P,p⟩ := early e
    rw [e,Set.union_empty]
    exact ⟨z,_,b.gate.earlier_witness b'.gate dis left right p⟩
  exact ⟨z,h.witness G m⟩

theorem step14 (dis : Disjoint K J) (le : E ≤ G)
    (left : (E.induce K).Connected) (right : (E.induce J).Connected)
    (early : D = ∅ → ∃ z x y P, Earlier E G z Z K J R S x y P) :
    ∃ A B z, Allocation E (Z ∪ D) b.gate.core b'.gate.core A B ∧ z ∈ Z ∪ D ∧
      Entry E G z A b.gate.society (nodes (U.wheel a).rim) ∧
      Entry E G z B b'.gate.society (nodes (T.wheel a').rim) := by
  obtain ⟨A,B,parts⟩ := h.allocation dis
  obtain ⟨z,P,p⟩ := h.restored dis left right early
  exact ⟨A,B,z,parts,p.apex,p.both le parts (fun _ a => b.gate.rim a)
    (fun _ a => b'.gate.rim a)⟩

#print axioms allocation
#print axioms witness
#print axioms restored
#print axioms step14
end Division
end ThreeCuts
end GNRS.Flat
