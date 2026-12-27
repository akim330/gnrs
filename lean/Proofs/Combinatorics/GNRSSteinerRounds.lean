import Proofs.Combinatorics.GNRSSteinerAttach

/-!
# Advancing all eligible clusters simultaneously

Each selected cluster chooses one actual attachment to the old labeled
set. The choice is indexed by the cluster name, so labels are constant
on clusters even when there are many possible attachment vertices.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ}
  {K U W : Set V} {r u : V → ℝ} {b d : ℝ} {t m : ℕ}
  {P : Parameters b t} {f g : V → K} {c : V → V}

/-- One round of growth through edges of length at most `P.q * d`.
If a vertex remains unassigned, any eligible neighbor was unassigned
before the round. This is the key to the arrival-time inequality. -/
theorem Round.next (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (sc : Scatters G l U b t d c) (H : Round G l r P d U f c m W g u) :
    ∃ W' g' u', Round G l r P d U f c (m + 1) W' g' u' := by
  let T := Attach G l U W g r c (P.q * d)
  let Can := fun i => ∃ a, T i a
  have pick (i : V) : ∃ a, Can i → T i a := by
    by_cases h : Can i
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨g i, fun e => (h e).elim⟩
  choose label chosen using pick
  let W' := {x | x ∈ W ∧ ¬ Can (c x)}
  let g' := fun x => if x ∈ W then label (c x) else g x
  let u' := fun x => if x ∈ W' then (m : ℝ) + 1 + 1 else u x
  have sub : W' ⊆ W := fun _ h => h.1
  have old (x) (hx : x ∉ W) : g' x = g x := ite_eq_right hx
  have perm (x) (hx : x ∉ W') : u' x = u x := ite_eq_right hx
  have monotone (x) : u x ≤ u' x := by
    by_cases h : x ∈ W'
    · simp [u', h, H.clipped x (sub h)]
    · exact (perm x h).symm.le
  have selected (x) (hx : x ∈ W) (h : x ∉ W') : T (c x) (g' x) := by
    change T (c x) (if x ∈ W then label (c x) else g x)
    rw [ite_eq_left hx]
    exact chosen _ (by_contra fun e => h ⟨hx, e⟩)
  have same (x) (hx : x ∈ U) (y) (hy : y ∈ U) (he : c x = c y) :
      (x ∈ W' ↔ y ∈ W') ∧ g' x = g' y ∧ u' x = u' y := by
    obtain ⟨hw, hg, hu⟩ := H.constant x hx y hy he
    have hw' : x ∈ W' ↔ y ∈ W' := by simp only [W', Set.mem_ofPred_eq, hw, he]
    refine ⟨hw', ?_, by simp only [u', hw', hu]⟩
    by_cases h : x ∈ W
    · simp only [g', ite_eq_left h, ite_eq_left (hw.mp h), he]
    · exact (old _ h).trans ((hg h).trans (old _ (mt hw.mpr h)).symm)
  refine ⟨W', g', u', ?_, sub.trans H.sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply H.toLabeled.extend sc sub old
    intro x hx h
    obtain ⟨_, z, hz, ze, w, hw, e, _, he⟩ := selected x hx h
    refine ⟨H.sub hx, ?_, z, hz, ze, w, hw, e, he⟩
    intro a ha ae
    obtain ⟨hw', hg, _⟩ := same a ha x (H.sub hx) ae
    exact ⟨mt hw'.mp h, hg⟩
  · intro x hx
    have hw := mt (@H.sub x) hx
    exact ⟨(old _ hw).trans (H.old x hx).1,
      (perm _ (mt (@sub x) hw)).trans (H.old x hx).2⟩
  · intro x hx y hy he
    obtain ⟨hw, hg, hu⟩ := same x hx y hy he
    exact ⟨hw, fun _ => hg, hu⟩
  · intro x hx
    simp [u', hx]
  · intro x hx a y e le
    by_cases h : x ∈ W'
    · have hy : y ∈ W := by
        by_contra h'
        exact h.2 ⟨g y, a, x, hx, rfl, y, h', e, le, rfl⟩
      have H' := monotone y
      rw [H.clipped y hy] at H'
      change (if x ∈ W' then (m : ℝ) + 1 + 1 else u x) ≤ _
      rw [ite_eq_left h]
      linarith
    · rw [perm _ h]
      exact (H.rise x hx a y e le).trans (add_le_add_left (monotone y) _)
  · intro x hx h
    by_cases hw : x ∈ W
    · exact (selected x hw h).1 x hx rfl
    · exact H.near x hx hw
  · intro x hx
    rw [Nat.cast_add, Nat.cast_one]
    by_cases hw : x ∈ W
    · obtain ⟨_, z, hz, ze, w, h, e, le, he⟩ := selected x hw hx
      rw [← he]
      have diam := sc.diam x (H.sub hw) z hz ze.symm
      have d1 := hl.triangle gc x z (g w)
      have d2 := hl.triangle gc z w (g w)
      linarith only [diam, d1, d2, hl.dist_le_edge gc e, le, H.moved w h]
    · rw [old x hw]
      have hq := P.q_pos
      linarith only [H.moved x hw, show 0 ≤ (P.q + 1) * d by positivity]

/-- Iterate the synchronous round at a fixed scale. -/
theorem Ready.rounds (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (sc : Scatters G l U b t d c) (H : Ready G l K r P d U f) (n : ℕ) :
    ∃ W g u, Round G l r P d U f c n W g u := by
  induction n with
  | zero => exact ⟨_, _, _, H.start c⟩
  | succ n ih =>
    obtain ⟨_, _, _, h⟩ := ih
    exact h.next gc hl hd sc

#print axioms Round.next
#print axioms Ready.rounds

end GNRS.Steiner
