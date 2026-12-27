import Proofs.Combinatorics.GNRSChannelRingArc
import Proofs.Combinatorics.GNRSTilesCanonical

/-!
# A prescribed wheel interval in an arbitrary rotation

A forward interval between two different blocks contains every
strictly intermediate block, without using any site beyond those
two endpoint blocks. This also applies to one-edge intervals.
-/

namespace GNRS.Flat.Wheel
open SimpleGraph Set Disc List Strip Tiles

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}
  {x y i : Fin n} {p q z : V} {A B : List V} (W : Wheel G n) (o : Fin n)

/-- Both inclusions preserve the original order, not merely the
set of vertices. -/
theorem between (lt : offset o x < offset o y) (hp : p ∈ W.block x)
    (hq : q ∈ W.block y) (rot : W.rim ~r Depth.Strip.two p A q B) :
    Depth.segment p A q <:+: W.run o (offset o x) (offset o y+1) ∧
      W.run o (offset o x+1) (offset o y) <:+: A := by
  let f := fun i => W.block (spin o i)
  let M := W.run o (offset o x+1) (offset o y)
  obtain ⟨L,U,e⟩ := List.append_of_mem hp
  obtain ⟨R,K,g⟩ := List.append_of_mem hq
  have h : Depth.segment p (U ++ M ++ R) q <:+:
      W.run o (offset o x) (offset o y+1) := by
    refine ⟨L,K,?_⟩
    have u := arc_add f (i := offset o x+1) (l := offset o x) (by omega) lt
    have v := arc_add f (l := offset o x) lt.le (Nat.le_succ (offset o y))
    rw [arc_single] at u
    rw [arc_single,← u] at v
    change _ = arc f (offset o x) (offset o y+1)
    rw [← v]
    simp [Depth.segment,M,run,f,spin_offset,e,g]
  obtain ⟨P,Q,t⟩ := h.trans (W.run_infix o (by omega) (offset_lt o y))
  have r : W.rim ~r Depth.Strip.two p (U ++ M ++ R) q (Q ++ P) := by
    refine (W.rotation o).trans ?_
    rw [← t]
    simpa [Depth.Strip.two,Depth.segment] using
      (List.isRotated_append (l := P) (l' := Depth.segment p (U ++ M ++ R) q ++ Q))
  have nd := rot.nodup_iff.mp W.neat
  have same := fixed_start nd (rot.symm.trans r)
  obtain ⟨eq,_⟩ := fixed_split nd.of_cons same
  rw [eq]
  exact ⟨h,U,R,rfl⟩

theorem between_inner (lt : offset o x < offset o i) (gt : offset o i < offset o y)
    (hp : p ∈ W.block x) (hq : q ∈ W.block y) (rot : W.rim ~r Depth.Strip.two p A q B) :
    nodes (W.block i) ⊆ nodes A := by
  intro v m
  exact (W.between o (lt.trans gt) hp hq rot).2.subset
    (arc_mem.mpr ⟨offset o i,lt,gt,by rwa [spin_offset]⟩)

theorem between_outer (lt : offset o x < offset o y) (hp : p ∈ W.block x)
    (hq : q ∈ W.block y) (rot : W.rim ~r Depth.Strip.two p A q B)
    (m : z ∈ Depth.segment p A q) :
    ∃ i, offset o x ≤ offset o i ∧ offset o i ≤ offset o y ∧ z ∈ W.block i := by
  obtain ⟨i,lo,hi,h⟩ := W.run_mem o (offset_lt o y) ((W.between o lt hp hq rot).1.subset m)
  exact ⟨i,lo,by omega,h⟩

#print axioms between
#print axioms between_inner
#print axioms between_outer

end GNRS.Flat.Wheel
