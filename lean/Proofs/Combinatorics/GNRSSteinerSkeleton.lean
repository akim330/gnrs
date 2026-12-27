import Proofs.Combinatorics.GNRSSteinerSpines

/-!
# Creating one connected group of clusters

Join a common root to the desired witness vertices in the region.
In every occupied height interval of each geodesic choose one seed.
After simultaneous growth the union contains every geodesic and is
connected. This avoids any requirement that the geodesics form a tree.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {S T A : Set V} {c : V → V} {o : V} {d : ℝ}

theorem Fill.internal (H : Fill G l S T d A c) (sub : T ⊆ S) {x : V} (hx : x ∈ A) :
    ∃ p : G.Walk x (c x), Inside {z | z ∈ A ∧ c z = c x} p ∧ Signed.cost l p ≤ d := by
  obtain ⟨p, hp, lp⟩ := H.route x hx
  refine ⟨p, hp.mono ?_, lp⟩
  rintro z (h | h)
  · subst z
    exact H.fixed _ (sub (H.lands x hx)) (H.lands x hx)
  · exact h

/-- Select a representative in each occupied interval. The default
at empty intervals is the root, and will not be used. -/
theorem representatives {I : Finset V} (p : ∀ i : I, G.Walk o i) (a : V → ℤ) :
    ∃ rep : I → ℤ → V, ∀ i x, x ∈ (p i).support →
      rep i (a x) ∈ (p i).support ∧ a (rep i (a x)) = a x := by
  have h (i : I) (m : ℤ) : ∃ z : V, (∃ x ∈ (p i).support, a x = m) →
      z ∈ (p i).support ∧ a z = m := by
    by_cases e : ∃ x ∈ (p i).support, a x = m
    · obtain ⟨x, hx, he⟩ := e
      exact ⟨x, fun _ => ⟨hx, he⟩⟩
    · exact ⟨o, fun h => (e h).elim⟩
  choose rep hr using h
  exact ⟨rep, fun i x hx => hr _ _ ⟨x, hx, rfl⟩⟩

/-- A packed group covering a prescribed finite witness set. -/
theorem skeleton [Fintype V] (hl : Lengths G l) (hd : 0 < d) (area : Area G S)
    {h : ℕ} {I : Finset V} (hi : I.card ≤ h + 1) (sub : ∀ x ∈ I, x ∈ S)
    (ho : o ∈ S) :
    ∃ A T c, Fill G l S T d A c ∧ T ⊆ S ∧ (∀ x ∈ I, x ∈ A) ∧
      Area G A ∧ Packed G l h d S T := by
  obtain ⟨D⟩ := area.intrinsic hl ⟨o, ho⟩
  have paths (i : I) := D.geodesic o ho i.val (sub _ i.property)
  choose p hp lp using paths
  let a := fun x => slot d (D.d o x)
  obtain ⟨rep, hr⟩ := representatives p a
  let T := {z | ∃ i : I, z ∈ (p i).support ∧ rep i (a z) = z}
  have ts : T ⊆ S := by
    rintro z ⟨i, hz, _⟩
    exact hp i z hz
  obtain ⟨A, c, H⟩ := fill (S := S) (T := T) hl hd (by rwa [Set.union_eq_self_of_subset_right ts])
  have all (i : I) (x) (hx : x ∈ (p i).support) : x ∈ A := by
    let z := rep i (a x)
    obtain ⟨hz, he⟩ := hr i x hx
    have zt : z ∈ T := ⟨i, hz, by rw [show a z = a x from he]⟩
    obtain ⟨q, hq, lq⟩ := D.geodesic x (hp i x hx) z (ts zt)
    have le := D.on_spine hl (hp i) (lp i) hx hz
    exact H.cover _ (hp i x hx) _ zt q (hq.mono Set.subset_union_left)
      (lq.trans_le (le.trans (slot_close hd he.symm)))
  refine ⟨A, T, c, H, ts, fun x hx => all ⟨x, hx⟩ x (p ⟨x, hx⟩).end_mem_support, ?_,
    packed_of_codes hl D ho hd hi rep ?_⟩
  · apply area_of_hub o
    intro x hx
    obtain ⟨q, hq, _⟩ := H.internal ts hx
    obtain ⟨i, hz, _⟩ := H.lands x hx
    obtain ⟨u, v, eq⟩ := Walk.mem_support_iff_exists_append.mp hz
    have hu : Inside A (u.append v) := by rw [← eq]; exact all i
    exact ⟨_, (hq.mono (fun _ h => h.1)).append hu.prefix.reverse⟩
  · rintro _ ⟨i, _, e⟩
    exact ⟨i, e⟩

#print axioms Fill.internal
#print axioms representatives
#print axioms skeleton

end GNRS.Steiner
