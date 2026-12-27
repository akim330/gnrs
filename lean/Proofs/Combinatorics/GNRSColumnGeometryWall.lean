import Proofs.Combinatorics.GNRSColumnGeometrySpin

/-!
# Projecting circulations across a separator of size at most two

For the interior A of one side, write the net flow into A from each
boundary vertex. These values sum to zero. If there are two boundary
vertices, join them by a virtual edge and give it the flow needed
to restore conservation. At a single boundary vertex no edge is needed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph Spin

/-- A side with interior A and boundary C. Only the boundary can
have neighbors outside the side. -/
structure Wall {V : Type*} (G : SimpleGraph V) (A C : Set V) : Prop where
  dis : Disjoint A C
  size : C.ncard ≤ 2
  closed : ∀ ⦃x y⦄, x ∈ A → G.Adj x y → y ∈ A ∪ C

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A C : Set V}
  {x y : V} {c d : V → V → ℤ}

/-- Completing the boundary preserves the ambient type. Vertices
outside the side are isolated. -/
def panel (G : SimpleGraph V) (A C : Set V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ i ∈ A ∪ C ∧ j ∈ A ∪ C ∧ (G.Adj i j ∨ i ∈ C ∧ j ∈ C)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.imp Adj.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Flow directed into A from the individual vertex x. -/
def flux (A : Set V) (c : V → V → ℤ) (x : V) := mass (keep A (c x))

/-- Restrict a flow to a side and compensate across its virtual edge. -/
def projectFlow (A C : Set V) (c : V → V → ℤ) (x y : V) :=
  if x ∈ A then c x y else if x ∈ C then
    keep A (c x) y + (if x ≠ y then keep C (flux A c) y else 0)
  else 0

namespace Wall
variable (W : Wall G A C)
include W

omit [Fintype V] in
lemma inside (hx : x ∈ A) (e : G.Adj x y) : (panel G A C).Adj x y :=
  ⟨e.ne,.inl hx,W.closed hx e,.inl e⟩

omit [Fintype V] in
lemma outside (hx : x ∈ C) : x ∉ A := fun h => Set.disjoint_left.mp W.dis h hx

lemma pair_set (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) : C = {x,y} := by
  have sub : ({x,y} : Set V) ⊆ C := Set.insert_subset_iff.mpr ⟨hx,Set.singleton_subset_iff.mpr hy⟩
  refine (Set.eq_of_subset_of_ncard_le sub ?_).symm
  rw [Set.ncard_pair ne]
  exact W.size

/-- The total boundary flux vanishes by conservation at the interior
vertices and cancellation of the internal incidences. -/
lemma flux_zero (hc : Circulation G c) : ∑ x, keep C (flux A c) x = 0 := by
  have column (y : V) : ∑ x, c x y = 0 := by
    simp_rw [hc.anti _ y, Finset.sum_neg_distrib, hc.balance, neg_zero]
  have total : ∑ x, flux A c x = 0 := by
    unfold flux mass
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [keep,hi,column]
  let f (x y : V) := if x ∈ A ∧ y ∈ A then c x y else 0
  have skew (x y : V) : f x y = -f y x := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [f,hx,hy,hc.anti x y]
  have inner : ∑ x, ∑ y, f x y = 0 := by
    have sym : ∑ x, ∑ y, f x y = -(∑ x, ∑ y, f x y) := by
      conv => rhs; rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => skew i j
    omega
  have split (x : V) : flux A c x = keep C (flux A c) x + ∑ y, f x y := by
    by_cases ha : x ∈ A
    · have hn := Set.disjoint_left.mp W.dis ha
      simp [keep,hn,flux,mass,f,ha]
    by_cases hb : x ∈ C
    · simp [keep,hb,ha,f]
    have zero : flux A c x = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ A
      · rw [keep_in hi]
        exact hc.support _ _ fun e => (W.closed hi e.symm).elim ha hb
      · exact keep_out hi _
    simp [zero,keep,hb,ha,f]
  have splitSum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => split i)
  rwa [Finset.sum_add_distrib,inner,add_zero,total,eq_comm] at splitSum

lemma opposite (hc : Circulation G c) (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) :
    flux A c x + flux A c y = 0 := by
  have h := W.flux_zero hc
  rw [W.pair_set hx hy ne] at h
  have expand (i : V) : keep {x,y} (flux A c) i =
      pulse x i * flux A c x + pulse y i * flux A c y := by
    by_cases ix : i = x
    · subst i
      simp [keep,pulse,ne]
    by_cases iy : i = y
    · subst i
      simp [keep,pulse,ne.symm]
    simp [keep,pulse,ix,iy]
  simpa only [expand,Finset.sum_add_distrib,← Finset.sum_mul,sum_pulse,one_mul] using h

omit W in
/-- Interior vertices retain their entire row, including all
incidences at boundary vertices. -/
lemma interior (hx : x ∈ A) (C : Set V) (c : V → V → ℤ) :
    projectFlow A C c x = c x := by
  ext y
  simp [projectFlow,hx]

omit W in
lemma exterior (hx : x ∉ A ∪ C) (c : V → V → ℤ) :
    projectFlow A C c x = 0 := by
  ext y
  simp [projectFlow,show x ∉ A from fun h => hx (.inl h),
    show x ∉ C from fun h => hx (.inr h)]

lemma boundary (hx : x ∈ C) (c : V → V → ℤ) (y : V) :
    projectFlow A C c x y =
      keep A (c x) y + (if x ≠ y then keep C (flux A c) y else 0) := by
  simp [projectFlow,W.outside hx,hx]

/-- Every projected row is antisymmetric. On the virtual edge this
is exactly the opposite-flux identity. -/
lemma anti (hc : Circulation G c) (x y : V) :
    projectFlow A C c x y = -projectFlow A C c y x := by
  have from_interior (i j : V) (hi : i ∈ A) : projectFlow A C c j i = c j i := by
    by_cases hj : j ∈ A
    · rw [interior hj]
    by_cases hj' : j ∈ C
    · rw [W.boundary hj',keep_in hi,keep_out (Set.disjoint_left.mp W.dis hi)]
      simp
    have no : j ∉ A ∪ C := fun h => h.elim hj hj'
    rw [exterior no,hc.support j i (fun e => no (W.closed hi e.symm))]
    rfl
  by_cases hx : x ∈ A
  · rw [interior hx, from_interior _ _ hx, hc.anti]
  by_cases hy : y ∈ A
  · rw [interior hy, from_interior _ _ hy, hc.anti]
  by_cases cx : x ∈ C <;> by_cases cy : y ∈ C
  · by_cases ne : x = y
    · subst y
      simp [W.boundary cx,keep,hx]
    have h := W.opposite hc cx cy ne
    simp [W.boundary cx,W.boundary cy,keep,hx,hy,cx,cy,ne,Ne.symm ne]
    omega
  all_goals simp [projectFlow,hx,hy,cx,cy,keep]

lemma support (hc : Circulation G c) {x y : V} (off : ¬ (panel G A C).Adj x y) :
    projectFlow A C c x y = 0 := by
  by_cases ha : x ∈ A
  · rw [interior ha]
    exact hc.support x y fun e => off (W.inside ha e)
  by_cases hx : x ∈ C
  · rw [W.boundary hx]
    have zero : keep A (c x) y = 0 := by
      by_cases hy : y ∈ A
      · rw [keep_in hy]
        exact hc.support x y fun e => off (W.inside hy e.symm).symm
      · exact keep_out hy _
    rw [zero,zero_add]
    split
    · rename_i ne
      exact keep_out (fun hy => off ⟨ne,.inr hx,.inr hy,.inr ⟨hx,hy⟩⟩) _
    · rfl
  · simp [projectFlow,ha,hx]

theorem project (hc : Circulation G c) : Circulation (panel G A C) (projectFlow A C c) := by
  refine ⟨W.anti hc, fun _ _ => W.support hc, ?_⟩
  intro x
  by_cases ha : x ∈ A
  · rw [interior ha,hc.balance]
  by_cases hx : x ∈ C
  · have row (y : V) : projectFlow A C c x y =
        keep A (c x) y + keep C (flux A c) y - pulse x y * flux A c x := by
      rw [W.boundary hx]
      by_cases e : x = y
      · subst y
        simp [pulse,keep,hx]
      · simp [pulse,e,Ne.symm e]
    simp only [row,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
      W.flux_zero hc,sum_pulse,one_mul,add_zero]
    exact sub_self _
  · simp [projectFlow,ha,hx]

end Wall

#print axioms Wall.inside
#print axioms Wall.outside
#print axioms Wall.pair_set
#print axioms Wall.flux_zero
#print axioms Wall.opposite
#print axioms Wall.interior
#print axioms Wall.exterior
#print axioms Wall.boundary
#print axioms Wall.anti
#print axioms Wall.support
#print axioms Wall.project

end GNRS.Column
