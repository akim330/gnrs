import Proofs.Combinatorics.GNRSDiscTripod

/-!
# Expanding the centers of a rooted tripod

Maximize the union of the two centers. Every external neighbor must
now belong to an arm. Distinct contacts on one arm would allow a
partition of that arm, with the piece away from its terminal absorbed
by the corresponding center. Thus the union has at most three external
neighbors, contradicting robustness. This replaces an augmenting
disjoint paths argument by a finite choice of branch sets.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {S R A B U W : Set V} {x y : V} {L : List V}
  {C : Fin 3 → Set V} {i : Fin 3}

/-- No other two centers can strictly enlarge the union X. -/
def Full (G : SimpleGraph V) (S R X : Set V) : Prop :=
  ∀ A B C, Tripod G S R A B C → ¬ X ⊂ A ∪ B

namespace Tripod

/-- Absorb the piece U from the i-th arm and retain W as the arm. -/
lemma absorb (p : Tripod G S R A B C) (su : U ⊆ C i) (sw : W ⊆ C i)
    (apart : Disjoint U W) (cu : (G.induce U).Connected) (cw : (G.induce W).Connected)
    (au : Touch G A U) (bw : Touch G B W) (uw : Touch G U W) (wr : (W ∩ R).Nonempty) :
    Tripod G S R (A ∪ U) B (fun j => if j = i then W else C j) := by
  let D := fun j => if j = i then W else C j
  have sub (j) : D j ⊆ C j := by
    by_cases e : j = i
    · subst j; simpa [D]
    simp [D,e]
  refine ⟨union_subset p.left (su.trans (p.arms i)), p.right, au.join p.ca cu, p.cb,
    Set.disjoint_union_left.mpr ⟨p.apart, (p.db i).symm.mono_left su⟩,
    fun j => (sub j).trans (p.arms j), ?_,
    fun j k h => (p.separate j k h).mono (sub j) (sub k), ?_,
    fun j => (p.db j).mono_right (sub j), ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · rw [ite_eq_left h]; exact cw
    · rw [ite_eq_right h]; exact p.conn j
  · intro j
    refine Set.disjoint_union_left.mpr ⟨(p.da j).mono_right (sub j), ?_⟩
    split
    · exact apart
    · exact (p.separate _ _ (Ne.symm ‹j ≠ i›)).mono_left su
  · intro j
    split
    · exact uw.mono subset_union_right Subset.rfl
    · exact (p.ta j).mono subset_union_left Subset.rfl
  · intro j
    split
    · exact bw
    · exact p.tb j
  · intro j
    split
    · exact wr
    · exact p.rim j

lemma absorb_forbidden (p : Tripod G S R A B C) (full : Full G S R (A ∪ B))
    (su : U ⊆ C i) (sw : W ⊆ C i) (apart : Disjoint U W)
    (cu : (G.induce U).Connected) (cw : (G.induce W).Connected)
    (au : Touch G A U) (bw : Touch G B W) (uw : Touch G U W) (wr : (W ∩ R).Nonempty) :
    False := by
  apply full _ _ _ (p.absorb su sw apart cu cw au bw uw wr)
  obtain ⟨v,hv⟩ := inhabited cu
  refine ⟨union_subset_union_left _ subset_union_left, ?_⟩
  intro back
  rcases back (show v ∈ A ∪ U ∪ B from .inl (.inr hv)) with h | h
  · exact Set.disjoint_left.mp (p.da i) h (su hv)
  · exact Set.disjoint_left.mp (p.db i) h (su hv)

/-- On a fixed arm all contacts from the left coincide with all
contacts from the right. -/
lemma contact (p : Tripod G S R A B C) (full : Full G S R (A ∪ B))
    (hx : x ∈ C i) (hy : y ∈ C i) (ax : ∃ a ∈ A, G.Adj a x) (by' : ∃ b ∈ B, G.Adj b y) :
    x = y := by
  by_contra ne
  obtain ⟨U,W,cover,apart,cu,cw,xu,yw,uw⟩ := divide (p.conn i) hx hy ne
  have su : U ⊆ C i := cover ▸ subset_union_left
  have sw : W ⊆ C i := cover ▸ subset_union_right
  obtain ⟨a,ha,ea⟩ := ax
  obtain ⟨b,hb,eb⟩ := by'
  have au : Touch G A U := ⟨a,ha,x,xu,ea⟩
  have bw : Touch G B W := ⟨b,hb,y,yw,eb⟩
  obtain ⟨v,hv,rv⟩ := p.rim i
  rw [← cover] at hv
  rcases hv with h | h
  · have f : Full G S R (B ∪ A) := by rwa [union_comm]
    exact p.flip.absorb_forbidden f sw su apart.symm cw cu bw au uw.symm ⟨v,h,rv⟩
  · exact p.absorb_forbidden full su sw apart cu cw au bw uw ⟨v,h,rv⟩

/-- An unused neighboring vertex could simply be adjoined. -/
lemma used (p : Tripod G S R A B C) (full : Full G S R (A ∪ B))
    (hx : x ∈ S \ (A ∪ B)) (hy : y ∈ A) (e : G.Adj x y) : ∃ i, x ∈ C i := by
  by_contra! bad
  have next : Tripod G S R (insert x A) B C := by
    refine ⟨insert_subset hx.1 p.left, p.right, insert_connected p.ca hy e, p.cb,
      ?_, p.arms, p.conn, p.separate, ?_, p.db,
      fun i => (p.ta i).mono (subset_insert _ _) Subset.rfl, p.tb, p.rim⟩
    · exact Set.disjoint_insert_left.mpr ⟨fun h => hx.2 (.inr h), p.apart⟩
    · exact fun i => Set.disjoint_insert_left.mpr ⟨bad i, p.da i⟩
  apply full _ _ _ next
  refine ⟨?_, fun back => hx.2 (back (.inl (.inl rfl)))⟩
  exact union_subset_union (subset_insert x A) Subset.rfl

variable [Finite V]

lemma few (p : Tripod G S R A B C) (full : Full G S R (A ∪ B)) :
    (ports G (S \ (A ∪ B)) (A ∪ B)).ncard ≤ 3 := by
  have witnesses (i) : ∃ v ∈ C i, ∃ u ∈ B, G.Adj u v := by
    obtain ⟨u, hu, v, hv, e⟩ := p.tb i
    exact ⟨v,hv,u,hu,e⟩
  choose t arm contactB using witnesses
  have sub : ports G (S \ (A ∪ B)) (A ∪ B) ⊆ Set.range t := by
    rintro x ⟨hx,y,hy,e⟩
    rcases hy with h | h
    · obtain ⟨i,k⟩ := p.used full hx h e
      exact ⟨i, (p.contact full k (arm i) ⟨y,h,e.symm⟩ (contactB i)).symm⟩
    · have f : Full G S R (B ∪ A) := by rwa [union_comm]
      rw [union_comm A B] at hx
      obtain ⟨i,k⟩ := p.flip.used f hx h e
      obtain ⟨u, hu, v, hv, uv⟩ := p.ta i
      have left : ∃ a ∈ A, G.Adj a v := ⟨u,hu,uv⟩
      exact ⟨i, (p.contact full hv (arm i) left (contactB i)).symm.trans
        (p.contact full hv k left ⟨y,h,e.symm⟩)⟩
  refine (ncard_le_ncard sub).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp)

/-- A robust society with no cross has no tripod, even as branch sets. -/
theorem impossible (p : Tripod G S (nodes L) A B C) (clear : Clear G S L)
    (nd : L.Nodup) (robust : Robust G S (nodes L)) : False := by
  let F := {X : Set V | ∃ U W D, Tripod G S (nodes L) U W D ∧ X = U ∪ W}
  obtain ⟨_, ⟨U,W,D,q,rfl⟩, best⟩ := F.exists_max_image Set.ncard (Set.toFinite _)
    ⟨A ∪ B, A, B, C, p, rfl⟩
  have f : Full G S (nodes L) (U ∪ W) := by
    intro X Y E t h
    exact (not_lt.mpr (best (X ∪ Y) ⟨X,Y,E,t,rfl⟩)) (ncard_lt_ncard h)
  have sub : U ∪ W ⊆ S \ nodes L := by
    rintro x (hx | hx)
    · exact ⟨q.left hx, Set.disjoint_left.mp (q.off clear nd) hx⟩
    · exact ⟨q.right hx, Set.disjoint_left.mp (q.flip.off clear nd) hx⟩
  exact not_lt.mpr (q.few f) (robust _ sub (inhabited q.ca).inl)

end Tripod

#print axioms Tripod.absorb
#print axioms Tripod.absorb_forbidden
#print axioms Tripod.contact
#print axioms Tripod.used
#print axioms Tripod.few
#print axioms Tripod.impossible
end GNRS.Disc
