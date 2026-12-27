import Proofs.Combinatorics.GNRSStripLift
import Proofs.Combinatorics.GNRSDepthStrands

/-!
# Stable cuts preserving private connections

During minimization of a splitting path regard a set B of protected
connections as extra terminals. Every extra terminal already has a
route to an ordinary terminal inside B. Hence the resulting path
still gives a stable split when the extra terminals are forgotten.
Track how these routes restrict after keeping the right side.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {K B R A : Set V} {a c x y : V}
  {W O P : List V}

/-- The retained part of a split, including the full path P. -/
def retain (G : SimpleGraph V) (K : Set V) (P O : List V) :=
  nodes P ∪ bank G (K \ nodes P) (nodes O)

theorem cut [Finite V] (f : Frame G K (a :: (W ++ c :: O)))
    (nw : W ≠ []) (no : O ≠ [])
    (sub : B ⊆ K) (guide : Disc.Access G B (nodes W ∪ nodes O))
    (start : Via G (K \ (nodes W ∪ nodes O ∪ B)) a c) :
    ∃ P, Slice G K a c W O P ∧ Disjoint (nodes P) B := by
  have full : nodes (a :: (W ++ c :: O)) ⊆ insert a (insert c (nodes W ∪ nodes O ∪ B)) := by
    intro v h
    simp only [mem_nodes,List.mem_cons,List.mem_append] at h
    rcases h with rfl|w|rfl|o
    · exact .inl rfl
    · exact .inr (.inr (.inl (.inl w)))
    · exact .inr (.inl rfl)
    exact .inr (.inr (.inl (.inr o)))
  obtain ⟨P,p,s,access⟩ := stable f.robust full start
  have off : Disjoint (nodes P) B := Set.disjoint_left.mpr fun _ h b => (s h).2 (.inr b)
  refine ⟨P,⟨f,nw,no,p,fun _ h => ⟨(s h).1,fun t => (s h).2 (.inl t)⟩,?_⟩,off⟩
  intro x h
  obtain ⟨z,hz,v⟩ := access x h
  rcases hz with r|b
  · exact ⟨z,r,v⟩
  obtain ⟨u,hu,t⟩ := guide z b
  exact ⟨u,hu,v.trans (t.mono (fun _ y => ⟨sub y,Set.disjoint_right.mp off y⟩))⟩

lemma right_closed (hx : x ∈ retain G K P O) (off : x ∉ P)
    (hy : y ∈ K) (e : G.Adj x y) : y ∈ retain G K P O :=
  Slice.closed (hx.resolve_left off) hy e

/-- Every protected route based in the retained half and avoiding
the splitting path stays on the retained side. -/
lemma stays (sub : A ⊆ K) (conn : (G.induce A).Connected)
    (ax : x ∈ A) (hx : x ∈ retain G K P O) (off : Disjoint (nodes P) A) :
    A ⊆ retain G K P O := by
  intro y hy
  apply propagate conn ax hx _ hy
  exact fun _ m _ n e u => right_closed u (Set.disjoint_right.mp off m) (sub n) e

/-- Routes to W or R that survive the cut necessarily reach R. -/
lemma survives (s : Slice G K a c W O P) (sub : B ⊆ K) (off : Disjoint (nodes P) B)
    (g : Disc.Access G B (nodes W ∪ R)) :
    Disc.Access G (B ∩ retain G K P O) R := by
  rintro x ⟨b,h⟩
  obtain ⟨y,t,A,z,q,ax,ay⟩ := g x b
  have keep := stays (z.trans sub) q ax h (off.mono_right z)
  have u : y ∈ R := by
    refine t.resolve_left fun wy => Set.disjoint_left.mp s.apart (s.left_sub wy) ?_
    exact (keep ay).resolve_left (Set.disjoint_right.mp off (z ay))
  exact ⟨y,u,Via.along q (subset_inter z keep) ax ay⟩

/-- If all protected routes end in the discarded arc then none
of the protected set remains. -/
lemma gone (s : Slice G K a c W O P) (sub : B ⊆ K) (off : Disjoint (nodes P) B)
    (g : Disc.Access G B (nodes W)) : Disjoint B (retain G K P O) := by
  apply Set.disjoint_left.mpr
  intro x b h
  have impossible := survives (R := ∅) s sub off (by simpa using g)
  obtain ⟨y,t,_⟩ := impossible x ⟨b,h⟩
  exact t

lemma drop_old (s : Slice G K a c W O P) : Disjoint (nodes W) (retain G K P O) := by
  refine gone s (fun x h => s.frame.inside ?_) ?_ (fun x h => ⟨x,h,Via.refl _ h⟩)
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  exact Set.disjoint_left.mpr (fun _ u v => (s.path u).2 (.inl v))

#print axioms retain
#print axioms cut
#print axioms right_closed
#print axioms stays
#print axioms survives
#print axioms gone
#print axioms drop_old
end GNRS.Strip
