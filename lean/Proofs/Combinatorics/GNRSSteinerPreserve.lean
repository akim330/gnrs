import Proofs.Combinatorics.GNRSSteinerEdit

/-!
# Preserving geometry outside the update

The vertices whose group can occur on a walk avoiding older groups
only decrease as assignments are made. Consequently packing for every
old group carries over. The same monotonicity allows retaining the
guards except at a dropped bag entry or the birth of a new group.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {s s' : Stage V} {S A : Set V} {B C : Finset ℕ}
  {x y : V} {d : ℝ} {h i j : ℕ}

/-- Packing at a single occupied vertex. -/
def AtCenter (G : SimpleGraph V) (l : V → V → ℝ) (h : ℕ) (d : ℝ) (s : Stage V)
    (x : V) : Prop := ∃ I : Finset V, I.card ≤ packing h ∧
  ∀ y, s.rank y = s.rank x → ∀ p : G.Walk (s.center x) (s.center y),
    Inside (s.below (s.rank x)) p → Signed.cost l p ≤ 2 * radius h d + d → s.center y ∈ I

theorem Reaches.weaken (hd : 0 < d) (H : Reaches G l h d s x i) (le : j ≤ i) :
    Reaches G l h d s x j := by
  obtain ⟨p, hp, lp⟩ := H
  exact ⟨p, hp, (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hd.le) _).trans lp⟩

namespace Edit
variable (E : Edit s s' S A B C)

include E

/-- Existing groups inherit their packing estimates because all their
new centers already existed in the same group. -/
theorem inherit_pack (H : Buffered G l h d s) (hx : 0 < s'.rank x)
    (old : ∀ y, s'.rank y = s'.rank x →
      ∃ z, s.rank z = s'.rank x ∧ s'.center y = s.center z) :
    AtCenter G l h d s' x := by
  obtain ⟨a, ha, ca⟩ := old x rfl
  obtain ⟨I, cnt, pack⟩ := H.pack a (hx.trans_eq ha.symm)
  refine ⟨I, cnt, ?_⟩
  intro y hy p hp lp
  obtain ⟨b, hb, cb⟩ := old y hy
  revert p
  rw [ca, cb]
  intro p hp lp
  exact pack b (hb.trans ha.symm) p (by rw [ha]; exact hp.mono (E.below _)) lp

/-- Old routes to cluster centers are still available. -/
theorem reaches (hx : 0 < s.rank x) (H : Reaches G l h d s x i) :
    Reaches G l h d s' x i := by
  obtain ⟨p, hp, lp⟩ := H
  unfold Reaches
  rw [(E.unchanged hx).2.1]
  exact ⟨p, hp.mono (E.part hx), lp⟩

/-- For a boundary point of an old group, it suffices that the new
region has not acquired any older entries. -/
theorem old_reserve (hd : 0 < d) (Z : Zone G s S B) (H : Buffered G l h d s)
    (budget : ∀ z, 0 < s.rank z → older C (s.rank z) ⊆ older B (s.rank z))
    (hx : 0 < s.rank x) {D : Finset ℕ} (fr : s'.front G x D) :
    Reaches G l h d s' x (older D (s'.rank x)).card := by
  rw [(E.unchanged hx).1]
  apply E.reaches hx
  rcases fr with rfl | ⟨y, hy, e, rfl⟩
  · exact H.reserve x hx ∅ (.inl rfl)
  obtain ⟨yo, ya⟩ := E.free hy
  have r := H.reserve x hx (s.bag y) (.inr ⟨y, yo, e, rfl⟩)
  by_cases hs : y ∈ S
  · rw [E.rest y hs ya]
    rw [Z.bag y hs] at r
    exact r.weaken hd (card_le_card (budget x hx))
  · rwa [E.out y hs]

/-- New vertices only need to exhibit their bound for the updated
region. Every remaining free neighbor is in that same region. -/
theorem new_reserve (hd : 0 < d) (Z : Zone G s S B) (hx : x ∈ A)
    (r : Reaches G l h d s' x (older C (s'.rank x)).card)
    {D : Finset ℕ} (fr : s'.front G x D) : Reaches G l h d s' x (older D (s'.rank x)).card := by
  rcases fr with rfl | ⟨y, hy, e, rfl⟩
  · exact r.weaken hd (by simp [older])
  · obtain ⟨yo, ya⟩ := E.free hy
    rwa [E.rest y (Z.closed _ (E.sub hx) _ yo e) ya]

/-- Verify guards by reducing to accepted endpoints before the edit.
The only additional obligations concern the dropped or new entries. -/
theorem preserve (hd : 0 < d) (Z : Zone G s S B) (H : Buffered G l h d s)
    (F : Frame G h s')
    (budget : ∀ z, 0 < s.rank z → older C (s.rank z) ⊆ older B (s.rank z))
    (added : ∀ i, 0 < i → ∀ x y (p : G.Walk x y), Inside (s'.below i) p →
      s'.accepts i y → s.accepts i y ∨ x ∈ S ∧ i ∈ C)
    (dropped : ∀ i ∈ B, i ∉ C → ∀ x ∈ S, x ∉ A → ∀ y (p : G.Walk x y), Inside (s'.below i) p →
      Signed.cost l p ≤ d → s'.accepts i y → False)
    (fresh : ∀ x ∈ A, Reaches G l h d s' x (older C (s'.rank x)).card)
    (packed : ∀ x, 0 < s'.rank x → AtCenter G l h d s' x) : Buffered G l h d s' := by
  refine ⟨F, ?_, ?_, packed⟩
  · intro i hi x y p hp lp ay
    rcases added i hi x y p hp ay with old | ⟨xs, ic⟩
    · have ix := H.guard i hi x y p (hp.mono (E.below i)) lp old
      by_cases xs : x ∈ S
      · rw [Z.bag x xs] at ix
        by_cases xa : x ∈ A
        · rw [E.fresh x xa]
          exact mem_union_left _ ix
        · rw [E.rest x xs xa]
          exact by_contra fun n => dropped i ix n x xs xa y p hp lp ay
      · rwa [E.out x xs]
    · by_cases xa : x ∈ A
      · rw [E.fresh x xa]
        exact mem_union_right _ ic
      · rwa [E.rest x xs xa]
  · intro x hx D fr
    by_cases xa : x ∈ A
    · exact E.new_reserve hd Z xa (fresh x xa) fr
    · exact E.old_reserve hd Z H budget (hx.trans_eq (E.rank x xa)) fr

end Edit

#print axioms Reaches.weaken
#print axioms Edit.inherit_pack
#print axioms Edit.reaches
#print axioms Edit.old_reserve
#print axioms Edit.new_reserve
#print axioms Edit.preserve

end GNRS.Steiner
