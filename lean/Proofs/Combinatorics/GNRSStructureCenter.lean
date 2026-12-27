import Proofs.Combinatorics.GNRSStructureFlap

/-!
# Assembling a central torso and the trees of its flaps

The central graph must contain all the original bag edges and
the complete rim of every component outside. Subtrees are required
only for the induced regions consisting of each component together
with its rim. After each attachment the first bag and first graph
stay fixed. Their intersection with the next region is exactly its rim.
-/

noncomputable section
open scoped Classical
namespace GNRS.Structure
open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {W X B C D U : Set V} {k : ℕ}
  {Good : Set V → SimpleGraph V → Prop}

/-- A permissible first piece. The strict decrease is needed for
recursive application to the ordinary induced graph of each child. -/
structure Center (G : SimpleGraph V) (W X : Set V) (k : ℕ)
    (Good : Set V → SimpleGraph V → Prop) (B : Set V) (H : SimpleGraph V) : Prop where
  sub : B ⊆ W
  nonempty : B.Nonempty
  request : X ⊆ B
  clique : H.IsClique X
  covers : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → H.Adj x y
  good : Good B H
  joins : ∀ C, Flap G W B C →
    H.IsClique (rim G B C) ∧ (rim G B C).ncard ≤ k ∧ (C ∪ rim G B C) ⊂ W

namespace Center

/-- Add components one by one, always including the full center. -/
def region (B : Set V) (F : Finset (Set V)) : Set V :=
  {x | x ∈ B ∨ ∃ D ∈ F, x ∈ D}

lemma first (F : Finset (Set V)) : B ⊆ region B F := fun _ h => Or.inl h

variable {F : Finset (Set V)}

lemma region_empty : region B ∅ = B := by ext; simp [region]

lemma region_sub (sub : B ⊆ W) (hf : ∀ D ∈ F, Flap G W B D) : region B F ⊆ W := by
  rintro x (b | ⟨D,d,m⟩)
  · exact sub b
  exact ((hf D d).sub m).1

lemma region_insert : region B (insert C F) = region B F ∪ (C ∪ rim G B C) := by
  ext x
  simp only [region,Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_union]
  constructor
  · rintro (b | ⟨D,eq|d,m⟩)
    · exact Or.inl (Or.inl b)
    · exact Or.inr (Or.inl (eq ▸ m))
    exact Or.inl (Or.inr ⟨D,d,m⟩)
  · rintro ((b | ⟨D,d,m⟩) | (c | r))
    · exact Or.inl b
    · exact Or.inr ⟨D,Or.inr d,m⟩
    · exact Or.inr ⟨C,Or.inl rfl,c⟩
    exact Or.inl r.1

/-- All previously attached flaps miss the interior of a new one. -/
lemma intersection (hf : ∀ D ∈ F, Flap G W B D) (fresh : C ∉ F) (c : Flap G W B C) :
    region B F ∩ (C ∪ rim G B C) = rim G B C := by
  ext x
  refine ⟨?_, fun r => ⟨Or.inl r.1, Or.inr r⟩⟩
  rintro ⟨m, h | r⟩
  · rcases m with b | ⟨D,d,v⟩
    · exact ((c.sub h).2 b).elim
    exact (Set.disjoint_left.mp (c.disjoint (hf D d) (fun eq => fresh (eq ▸ d))) h v).elim
  exact r

/-- An edge of the enlarged region either stays in the old region
or is covered inside the child, including its rim. -/
lemma region_edges (sub : U ⊆ W) (inc : B ⊆ U) (c : Flap G W B C)
    (x : V) (hx : x ∈ U ∪ (C ∪ rim G B C)) (y : V) (hy : y ∈ U ∪ (C ∪ rim G B C))
    (e : G.Adj x y) :
    (x ∈ U ∧ y ∈ U) ∨ (x ∈ C ∪ rim G B C ∧ y ∈ C ∪ rim G B C) := by
  have split {z : V} (h : z ∈ U ∪ (C ∪ rim G B C)) : z ∈ U ∨ z ∈ C := by
    rcases h with u | m | r
    · exact Or.inl u
    · exact Or.inr m
    exact Or.inl (inc r.1)
  rcases split hx with a|a <;> rcases split hy with b|b
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨c.exit b (sub a) e.symm, Or.inl b⟩
  · exact Or.inr ⟨Or.inl a, c.exit a (sub b) e⟩
  exact Or.inr ⟨Or.inl a, Or.inl b⟩

variable (b : Center G W X k Good B H) (conn : (G.induce W).Connected)
  (children : ∀ C, Flap G W B C →
    ∃ T : Tree G (C ∪ rim G B C) k Good, T.Accepts (rim G B C))

include b conn children in
/-- Attach any finite collection of the children. -/
theorem partial_tree (F : Finset (Set V)) (hf : ∀ D ∈ F, Flap G W B D) :
    ∃ S : Tree G (region B F) k Good, S.bag 0 = B ∧ S.graph 0 = H := by
  induction F using Finset.induction_on with
  | empty =>
    rw [region_empty]
    exact ⟨Tree.one H b.good b.covers,rfl,rfl⟩
  | @insert C F fresh ih =>
    have c := hf C (Finset.mem_insert_self _ _)
    have rest : ∀ D ∈ F, Flap G W B D := fun D d => hf D (Finset.mem_insert_of_mem d)
    obtain ⟨S,bag,graph⟩ := ih rest
    obtain ⟨T,acc⟩ := children C c
    have eq := intersection rest fresh c
    obtain ⟨complete,small,_⟩ := b.joins C c
    have seam : S.Seam T := by
      refine ⟨?_,?_,?_,?_,region_edges (region_sub b.sub rest) (first F) c⟩
      · rw [eq,Tree.Accepts,bag,graph]
        exact ⟨rim_sub,complete⟩
      · rwa [eq]
      · rw [eq]
        exact c.meets conn b.sub b.nonempty
      rwa [eq]
    rw [region_insert (G := G)]
    exact ⟨Tree.attach seam,(Tree.attach_root seam).trans bag,(Tree.attach_graph seam).trans graph⟩

include b conn children in
/-- Every vertex outside the bag appears in one of the attached
components. This finishes the central step. -/
theorem tree [Finite V] : ∃ S : Tree G W k Good, S.Accepts X := by
  let F := {C | Flap G W B C}.toFinite.toFinset
  have mem (C : Set V) : C ∈ F ↔ Flap G W B C := Set.Finite.mem_toFinset _
  have all : ∀ D ∈ F, Flap G W B D := fun D d => (mem D).mp d
  have eq : region B F = W := by
    refine Set.Subset.antisymm (region_sub b.sub all) ?_
    intro x hx
    by_cases h : x ∈ B
    · exact first F h
    obtain ⟨C,c,m⟩ := Flap.exists_mem G (show x ∈ W \ B from ⟨hx,h⟩)
    exact Or.inr ⟨C,(mem C).mpr c,m⟩
  have ok := b.partial_tree conn children F all
  rw [eq] at ok
  obtain ⟨S,bag,graph⟩ := ok
  refine ⟨S,?_⟩
  rw [Tree.Accepts, bag, graph]
  exact ⟨b.request,b.clique⟩

#print axioms Center
#print axioms region
#print axioms first
#print axioms region_empty
#print axioms region_sub
#print axioms region_insert
#print axioms intersection
#print axioms region_edges
#print axioms partial_tree
#print axioms tree

end Center
end GNRS.Structure
