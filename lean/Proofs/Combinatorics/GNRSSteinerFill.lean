import Proofs.Combinatorics.GNRSSteinerAreas

/-!
# Simultaneous growth from an arbitrary seed set

The same operation is used to form a group around its initial centers
and to enlarge older groups at a boundary. We use the intrinsic metric
on the region together with the seeds. A common ordering breaks ties,
so a shortest path to a chosen seed keeps that seed at every step.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {S T A : Set V} {x y z : V} {d : ℝ} {c : V → V}

/-- A simultaneous growth of radius `d` from seeds `T` into `S`.
Each new point of `A` reaches its seed without leaving its own part
until the final vertex. The seeds may lie outside `S`. -/
structure Fill (G : SimpleGraph V) (l : V → V → ℝ) (S T : Set V) (d : ℝ)
    (A : Set V) (c : V → V) : Prop where
  sub : A ⊆ S
  lands : ∀ x ∈ A, c x ∈ T
  route : ∀ x ∈ A, ∃ p : G.Walk x (c x),
    Inside {z | z = c x ∨ z ∈ A ∧ c z = c x} p ∧ Signed.cost l p ≤ d
  cover : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, Inside (S ∪ T) p →
    Signed.cost l p ≤ d → x ∈ A
  fixed : ∀ x ∈ S, x ∈ T → x ∈ A ∧ c x = x

theorem Intrinsic.tri (D : Intrinsic G l S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    D.d x z ≤ D.d x y + D.d y z := by
  obtain ⟨p, hp, lp⟩ := D.geodesic x hx y hy
  obtain ⟨q, hq, lq⟩ := D.geodesic y hy z hz
  exact (D.minimal _ _ _ (hp.append hq)).trans_eq (by rw [Signed.cost_append, lp, lq])

theorem Intrinsic.symm (hl : Lengths G l) (D : Intrinsic G l S)
    (hx : x ∈ S) (hy : y ∈ S) : D.d x y = D.d y x := by
  obtain ⟨p, hp, lp⟩ := D.geodesic x hx y hy
  obtain ⟨q, hq, lq⟩ := D.geodesic y hy x hx
  exact le_antisymm ((D.minimal _ _ _ hq.reverse).trans_eq ((hl.cost_reverse q).trans lq))
    ((D.minimal _ _ _ hp.reverse).trans_eq ((hl.cost_reverse p).trans lp))

/-- First minimize distance, then a fixed numbering. -/
theorem choose_nearest [Fintype V] (f : V → V → ℝ) (ht : T.Nonempty) :
    ∃ c : V → V, (∀ x, c x ∈ T) ∧ ∀ x y, y ∈ T → f x (c x) ≤ f x y ∧
      (f x (c x) = f x y → Fintype.equivFin V (c x) ≤ Fintype.equivFin V y) := by
  have h (x : V) : ∃ z ∈ T, ∀ y ∈ T, f x z ≤ f x y ∧
      (f x z = f x y → Fintype.equivFin V z ≤ Fintype.equivFin V y) := by
    let I := (univ : Finset V).filter (· ∈ T)
    have hi : ∀ v, v ∈ I ↔ v ∈ T := by simp [I]
    obtain ⟨v, hv⟩ := ht
    obtain ⟨w, hw, min⟩ := exists_min_image I (f x) ⟨v, (hi v).mpr hv⟩
    obtain ⟨z, hz, tie⟩ := exists_min_image (I.filter fun u => f x u = f x w)
      (Fintype.equivFin V) ⟨w, mem_filter.mpr ⟨hw, rfl⟩⟩
    obtain ⟨hz', he⟩ := mem_filter.mp hz
    exact ⟨z, (hi z).mp hz', fun y hy => ⟨he.trans_le (min y ((hi y).mpr hy)),
      fun e => tie y (mem_filter.mpr ⟨(hi y).mpr hy, e.symm.trans he⟩)⟩⟩
  choose c hc h' using h
  exact ⟨c, hc, h'⟩

/-- A point on the way to the preferred seed has the same preferred
seed. The triangle inequality gives both ties if neither choice wins
strictly, and the fixed numbering then gives equality. -/
theorem Intrinsic.inherit [Fintype V] (D : Intrinsic G l S)
    (hc : ∀ x, c x ∈ T)
    (pick : ∀ x y, y ∈ T → D.d x (c x) ≤ D.d x y ∧
      (D.d x (c x) = D.d x y → Fintype.equivFin V (c x) ≤ Fintype.equivFin V y))
    (ct : T ⊆ S) (hx : x ∈ S) (hz : z ∈ S)
    (he : D.d x z + D.d z (c x) ≤ D.d x (c x)) : c z = c x := by
  have h := D.tri hx hz (ct (hc z))
  obtain ⟨a, b⟩ := pick x (c z) (hc z)
  obtain ⟨a', b'⟩ := pick z (c x) (hc x)
  exact (Fintype.equivFin V).injective (le_antisymm (b' (by linarith)) (b (by linarith)))

/-- Simultaneous growth, including the case of an empty seed set. -/
theorem fill [Fintype V] (hl : Lengths G l) (hd : 0 < d) (area : Area G (S ∪ T)) :
    ∃ A c, Fill G l S T d A c := by
  by_cases ht : T.Nonempty
  case neg =>
    exact ⟨∅, id, Set.empty_subset S, fun _ h => h.elim, fun _ h => h.elim,
      fun _ _ y hy => (ht ⟨y, hy⟩).elim, fun x _ hx => (ht ⟨x, hx⟩).elim⟩
  have ct : T ⊆ S ∪ T := Set.subset_union_right
  obtain ⟨D⟩ := area.intrinsic hl (ht.mono ct)
  obtain ⟨c, hc, pick⟩ := choose_nearest D.d ht
  let A := {x | x ∈ S ∧ D.d x (c x) ≤ d}
  have fix (x : V) (hx : x ∈ T) : c x = x ∧ D.d x (c x) ≤ 0 := by
    have le := (pick x x hx).1.trans (D.minimal _ _ _ (inside_nil G (ct hx)))
    obtain ⟨p, _, lp⟩ := D.geodesic x (ct hx) _ (ct (hc x))
    exact ⟨(hl.cost_zero p (le_antisymm (lp.trans_le le) (hl.cost_nonneg p))).symm, le⟩
  refine ⟨A, c, fun _ h => h.1, fun _ _ => hc _, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, lp⟩ := D.geodesic x (.inl hx.1) _ (ct (hc x))
    refine ⟨p, fun z hz => ?_, lp.trans_le hx.2⟩
    obtain ⟨q, s, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
    rw [Signed.cost_append] at lp
    have a := D.minimal _ _ _ hp.prefix
    have b := D.minimal _ _ _ hp.suffix
    have e := D.inherit hc pick ct hp.left hp.prefix.right (by linarith only [lp, a, b])
    rcases hp.prefix.right with h | h
    · exact .inr ⟨⟨h, by rw [e]; linarith only [hx.2, lp, b, hl.cost_nonneg q]⟩, e⟩
    · exact .inl ((fix z h).1.symm.trans e)
  · intro x hx y hy p hp le
    exact ⟨hx, (pick x y hy).1.trans ((D.minimal _ _ p hp).trans le)⟩
  · exact fun x hx h => ⟨⟨hx, (fix x h).2.trans hd.le⟩, (fix x h).1⟩

/-- Adjoining boundary seeds preserves internal connectivity. -/
theorem Area.with_boundary (area : Area G S) (hs : S.Nonempty)
    (adj : ∀ z ∈ T, z ∈ S ∨ ∃ y ∈ S, G.Adj z y) : Area G (S ∪ T) := by
  obtain ⟨o, ho⟩ := hs
  apply area_of_hub o
  intro x hx
  have route (z) (hz : z ∈ S) : ∃ p : G.Walk z o, Inside (S ∪ T) p := by
    obtain ⟨p, hp⟩ := area z hz o ho
    exact ⟨p, hp.mono Set.subset_union_left⟩
  rcases hx with hx | hx
  · exact route x hx
  rcases adj x hx with h | ⟨y, hy, e⟩
  · exact route x h
  obtain ⟨p, hp⟩ := route y hy
  exact ⟨_, hp.cons e (.inr hx)⟩

#print axioms Intrinsic.tri
#print axioms Intrinsic.symm
#print axioms choose_nearest
#print axioms Intrinsic.inherit
#print axioms fill
#print axioms Area.with_boundary

end GNRS.Steiner
