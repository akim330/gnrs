import Proofs.Combinatorics.GNRSRouteFrontier

/-!
# Augmenting disjoint arms while preserving the labels

If S cannot be separated from Y at the order of the given family,
there is a sequence of single-arm moves at the end of which a new
arm fits. The moves preserve the prescribed ends in Y. In particular
any predicate on families stable under such moves survives augmentation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Set Disc List

variable {V ι : Type*} {G : SimpleGraph V} {S Y : Set V} {r : ι → V}
  {P Q : Rack G S Y r} {s x y : V}

/-- Trim back to the last visit to Y before reaching the source. -/
lemma last_target {L : List V} (hs : s ∈ S) (e : ∃ l, L = l ++ [s])
    (c : L.IsChain G.Adj) (nd : L.Nodup) (hit : ∃ x ∈ L, x ∈ Y) :
    ∃ z ∈ Y, ∃ a : Arm G S Y z, nodes a.path ⊆ nodes L := by
  induction L with
  | nil => simp at hit
  | cons u L ih =>
    by_cases h : ∃ x ∈ L, x ∈ Y
    · have t : ∃ l, L = l ++ [s] := by
        obtain ⟨l,e⟩ := e
        cases l with
        | nil =>
          have b : L = [] := (List.cons.inj e).2
          simp [b] at h
        | cons a l => exact ⟨l,(List.cons.inj e).2⟩
      obtain ⟨z,m,a,sub⟩ := ih t c.tail nd.of_cons h
      exact ⟨z,m,a,fun _ ha => List.mem_cons_of_mem _ (sub ha)⟩
    have clean (x) (h' : x ∈ u :: L) (hx : x ∈ Y) : x = u :=
      (List.mem_cons.mp h').resolve_right (fun m => h ⟨x,m,hx⟩)
    obtain ⟨x,m,hx⟩ := hit
    exact ⟨u,clean x m hx ▸ hx,⟨s,hs,_,⟨⟨L,rfl⟩,e,c,nd⟩,clean⟩,Subset.rfl⟩

/-- The source-to-target connectivity lower bound in separation form. -/
def Strong (G : SimpleGraph V) (S Y : Set V) (k : ℕ) : Prop :=
  ∀ A B, Grid.Separation G A B → S ⊆ A → Y ⊆ B → k ≤ (A ∩ B).ncard

namespace Rack

/-- One-arm augmentation. No finiteness of the ambient graph or
disjointness of S and Y is required. -/
theorem augment [Finite ι] (P : Rack G S Y r) (h : Strong G S Y (Nat.card ι + 1)) :
    ∃ Q, Moves P Q ∧ ∃ z ∈ Y, ∃ a : Arm G S Y z, nodes a.path ⊆ Q.free := by
  have success : ¬Disjoint P.zone Y := by
    intro fail
    obtain ⟨A,B,sep,sa,yb,le⟩ := blocked fail
    exact Nat.not_lt_of_ge le (h A B sep sa yb)
  obtain ⟨x,⟨Q,m,s,src,p⟩,hx⟩ := Set.not_disjoint_iff.mp success
  obtain ⟨L,c,f⟩ := p.symm.line
  obtain ⟨z,hz,a,b⟩ := last_target src c.last c.chain c.nd ⟨x,c.start,hx⟩
  exact ⟨Q,m,z,hz,a,b.trans f⟩


#print axioms augment
#print axioms GNRS.Route.Strong
#print axioms GNRS.Route.last_target

end Rack
end GNRS.Route
