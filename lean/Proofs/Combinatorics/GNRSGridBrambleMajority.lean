import Proofs.Combinatorics.GNRSGridInterfaces

/-!
# A bramble from well-linked vertices

Take all connected sets containing a strict majority of the marked vertices.
They pairwise intersect. After deleting any sufficiently small set, one of
the surviving components still has a majority. Indeed, if all components
were small, every union of them would be small by well-linkedness.
-/

namespace GNRS.Grid.Bramble
open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V} {D S X : Set V}

/-- Connectivity witnessed by simple paths in the original graph. -/
def Inside (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ S

/-- The bramble used in the path extraction argument. -/
def majority (G : SimpleGraph V) (X : Set V) : Set (Set V) :=
  {S | Inside G S ∧ X.ncard < 2 * (X ∩ S).ncard}

/-- A union of components off the deleted set is closed under any step
that avoids the deletion. -/
private def ClosedOff (G : SimpleGraph V) (D S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y, G.Adj x y → y ∉ D → y ∈ S

/-- Reachability from a root after deleting `D`. The set is empty if the
root itself was deleted. -/
private def region (G : SimpleGraph V) (D : Set V) (x : V) : Set V :=
  {y | ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∉ D}

private lemma region_disjoint (G : SimpleGraph V) (D : Set V) (x : V) :
    Disjoint (region G D x) D := by
  refine Set.disjoint_left.mpr ?_
  rintro y ⟨p, hp⟩
  exact hp y p.end_mem_support

private lemma region_closed (G : SimpleGraph V) (D : Set V) (x : V) :
    ClosedOff G D (region G D x) := by
  rintro y ⟨p, hp⟩ z e hz
  refine ⟨p.append (.cons e .nil), fun w hw ↦ ?_⟩
  rcases (Walk.mem_support_append_iff _ _).mp hw with h | h
  · exact hp w h
  · simp at h
    rcases h with rfl | rfl
    · exact hp _ p.end_mem_support
    · exact hz

/-- Every initial segment of a witnessing walk still avoids the deletion. -/
private lemma region_support {x y : V} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∉ D)
    {z : V} (hz : z ∈ p.support) : z ∈ region G D x := by
  classical
  exact ⟨p.takeUntil z hz, fun w hw ↦ hp w (p.support_takeUntil_subset_support hz hw)⟩

/-- Join two vertices through the root, then erase loops. -/
private lemma region_inside (G : SimpleGraph V) (D : Set V) (x : V) :
    Inside G (region G D x) := by
  classical
  rintro y ⟨p, hp⟩ z ⟨q, hq⟩
  let w := p.reverse.append q
  refine ⟨w.bypass, w.bypass_isPath, fun t ht ↦ ?_⟩
  rcases (Walk.mem_support_append_iff _ _).mp (w.support_bypass_subset_support ht) with h | h
  · exact region_support p hp (by simpa using h)
  · exact region_support q hq h

variable [Fintype V]

/-- Counting the marked vertices forces two strict majorities to overlap. -/
lemma meet {S T : Set V} (hS : S ∈ majority G X) (hT : T ∈ majority G X) :
    (S ∩ T).Nonempty := by
  by_contra hn
  have hd : Disjoint (X ∩ S) (X ∩ T) :=
    Set.disjoint_left.mpr fun x h h' ↦ hn ⟨x, h.2, h'.2⟩
  have h := Set.ncard_le_ncard (show (X ∩ S) ∪ (X ∩ T) ⊆ X from
    Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  rw [Set.ncard_union_eq hd] at h
  have := hS.2
  have := hT.2
  omega

/-- The separation produced by a closed set has separator exactly `D`.
If there are more than `|D|` marked vertices outside the set, at most
`|D|` can lie inside. -/
private lemma small (hX : WellLinked G X) (hD : 3 * D.ncard + 2 ≤ X.ncard)
    (hc : ClosedOff G D S) (hs : (X ∩ S).ncard + D.ncard < X.ncard) :
    (X ∩ S).ncard ≤ D.ncard := by
  have sep : Separation G (S ∪ D) (Sᶜ ∪ D) := by
    constructor
    · ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ]
      tauto
    · intro x hx y hy e
      have hxS := hx.1.resolve_right fun h ↦ hx.2 (Or.inr h)
      exact hy.2 (Or.inl (hc x hxS y e fun h ↦ hy.2 (Or.inr h)))
  have he : (S ∪ D) ∩ (Sᶜ ∪ D) = D := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    tauto
  have hl := hX _ _ sep (by rw [he]; omega)
  rw [he] at hl
  rcases hl with h | h
  · exact (Set.ncard_le_ncard
      (show X ∩ S ⊆ X ∩ (S ∪ D) from fun _ hx ↦ ⟨hx.1, Or.inl hx.2⟩)).trans h
  · have cov : X ⊆ (X ∩ S) ∪ (X ∩ (Sᶜ ∪ D)) := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨hx, hxS⟩
      · exact Or.inr ⟨hx, Or.inl hxS⟩
    have := (Set.ncard_le_ncard cov).trans (Set.ncard_union_le _ _)
    omega

/-- Two small unions of components together still leave more than
`|D|` marked vertices outside, so their union remains small. -/
private lemma small_union (hX : WellLinked G X) (hD : 3 * D.ncard + 2 ≤ X.ncard)
    {S T : Set V} (hs : ClosedOff G D S ∧ (X ∩ S).ncard ≤ D.ncard)
    (ht : ClosedOff G D T ∧ (X ∩ T).ncard ≤ D.ncard) :
    ClosedOff G D (S ∪ T) ∧ (X ∩ (S ∪ T)).ncard ≤ D.ncard := by
  have hc : ClosedOff G D (S ∪ T) := by
    intro x hx y e hy
    exact Or.imp (fun h ↦ hs.1 _ h y e hy) (fun h ↦ ht.1 _ h y e hy) hx
  refine ⟨hc, small hX hD hc ?_⟩
  rw [Set.inter_union_distrib_left]
  have hu := Set.ncard_union_le (X ∩ S) (X ∩ T)
  have := hs.2
  have := ht.2
  omega

/-- Any small deletion misses a member of the majority bramble. -/
lemma survives (hX : WellLinked G X) (hD : 3 * D.ncard + 2 ≤ X.ncard) :
    ∃ S ∈ majority G X, Disjoint S D := by
  by_contra hn
  -- Otherwise no single component has a strict majority.
  have one (x : V) : ClosedOff G D (region G D x) ∧ (X ∩ region G D x).ncard ≤ D.ncard := by
    have h : 2 * (X ∩ region G D x).ncard ≤ X.ncard :=
      le_of_not_gt fun h ↦ hn ⟨_, ⟨region_inside G D x, h⟩, region_disjoint G D x⟩
    exact ⟨region_closed G D x, small hX hD (region_closed G D x) (by omega)⟩
  -- Inductively even a union of components would then be small.
  have many (A : Set V) : ClosedOff G D (⋃ x ∈ A, region G D x) ∧
      (X ∩ ⋃ x ∈ A, region G D x).ncard ≤ D.ncard := by
    induction A, (Set.toFinite A) using Set.Finite.induction_on with
    | empty => simp [ClosedOff]
    | insert _ _ ih =>
      rw [Set.biUnion_insert]
      exact small_union hX hD (one _) ih
  -- But all marked vertices outside the deletion lie in such a union.
  let U := ⋃ x ∈ (Set.univ : Set V), region G D x
  have cov : X ⊆ (X ∩ U) ∪ D := by
    intro x hx
    by_cases hd : x ∈ D
    · exact Or.inr hd
    · refine Or.inl ⟨hx, Set.mem_iUnion₂.mpr ⟨x, Set.mem_univ _, .nil, ?_⟩⟩
      simpa using hd
  have hu : (X ∩ U).ncard ≤ D.ncard := (many Set.univ).2
  have := (Set.ncard_le_ncard cov).trans (Set.ncard_union_le _ _)
  omega

#print axioms Inside
#print axioms majority
#print axioms ClosedOff
#print axioms region
#print axioms region_disjoint
#print axioms region_closed
#print axioms region_support
#print axioms region_inside
#print axioms meet
#print axioms small
#print axioms small_union
#print axioms survives

end GNRS.Grid.Bramble
