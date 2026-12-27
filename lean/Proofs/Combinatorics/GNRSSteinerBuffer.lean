import Proofs.Combinatorics.GNRSSteinerClique

/-!
# The buffer update for one invisible group

When a region loses sight of group `i`, grow only from boundary points
of younger groups. This protects every route which avoids older groups.
In particular a newly assigned vertex inherits both the group and the
cluster of its actual boundary seed. The discarded entry pays for this
growth out of the reserve on that boundary.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {s s' : Stage V} {S A : Set V} {B : Finset ℕ} {d : ℝ} {h i j : ℕ}
  {x y : V} {c : V → V}

/-- The relevant boundary consists of assigned points of strictly
younger groups. -/
def rim (G : SimpleGraph V) (s : Stage V) (S : Set V) (i : ℕ) : Set V :=
  {z | 0 < s.rank z ∧ s.rank z < i ∧ ∃ y ∈ S, G.Adj y z}

/-- The transition data for dropping the invisible group `i`. -/
structure Grow (G : SimpleGraph V) (l : V → V → ℝ) (d : ℝ)
    (s s' : Stage V) (S A : Set V) (B : Finset ℕ) (i : ℕ) (c : V → V) : Prop
    extends Edit s s' S A B (B.erase i) where
  entry : i ∈ B
  missing : ¬ Sees G s S i
  fill : Fill G l S (rim G s S i) d A c
  inherit_rank : ∀ x ∈ A, s'.rank x = s.rank (c x)
  inherit_center : ∀ x ∈ A, s'.center x = s.center (c x)

namespace Grow
variable (N : Grow G l d s s' S A B i c)
include N

theorem route (hx : x ∈ A) :
    ∃ p : G.Walk x (c x), Inside (s'.part x) p ∧ Signed.cost l p ≤ d := by
  obtain ⟨p, hp, lp⟩ := N.fill.route _ hx
  refine ⟨p, hp.mono ?_, lp⟩
  rintro z (e | ⟨hz, e⟩)
  · subst z
    have u := N.unchanged (N.fill.lands _ hx).1
    exact ⟨u.1.trans (N.inherit_rank _ hx).symm, u.2.1.trans (N.inherit_center _ hx).symm⟩
  · exact ⟨(N.inherit_rank _ hz).trans ((congrArg s.rank e).trans (N.inherit_rank _ hx).symm),
      (N.inherit_center _ hz).trans ((congrArg s.center e).trans (N.inherit_center _ hx).symm)⟩

/-- Every point in a positive group reaches some old point of that
group, including the trivial route when it was already assigned. -/
theorem old (hx : 0 < s'.rank x) :
    ∃ z, s.rank z = s'.rank x ∧ s'.center x = s.center z ∧
      ∃ p : G.Walk x z, Inside {a | s'.rank a = s'.rank x} p := by
  by_cases xa : x ∈ A
  · obtain ⟨p, hp, _⟩ := N.route xa
    exact ⟨_, (N.inherit_rank _ xa).symm, N.inherit_center _ xa,
      p, hp.mono (fun _ h => h.1)⟩
  · have u := N.unchanged (hx.trans_eq (N.rank _ xa))
    exact ⟨x, u.1.symm, u.2.1, .nil, inside_nil G rfl⟩

theorem linked (F : Frame G h s) (hj : 0 < j) : Area G {z | s'.rank z = j} := by
  intro x hx y hy
  change s'.rank x = j at hx
  change s'.rank y = j at hy
  obtain ⟨a, ha, _, p, hp⟩ := N.old (hj.trans_eq hx.symm)
  obtain ⟨b, hb, _, q, hq⟩ := N.old (hj.trans_eq hy.symm)
  rw [hx] at ha hp
  rw [hy] at hb hq
  obtain ⟨r, hr⟩ := F.linked _ hj a ha b hb
  have hr' : Inside {z | s'.rank z = j} r := by
    intro z hz
    have h : s.rank z = j := hr z hz
    exact (N.unchanged (hj.trans_eq h.symm)).1.trans h
  exact ⟨_, (hp.append hr').append hq.reverse⟩

theorem frame [Finite V] (Z : Zone G s S B) (F : Frame G h s) : Frame G h s' := by
  apply N.toEdit.frame Z F
  · rw [union_eq_left.mpr (erase_subset _ _)]
    exact Z.width F
  · exact fun _ hj => N.count.trans_lt (Z.age F (mem_of_mem_erase hj))
  · intro x hx
    obtain ⟨pos, lt, y, hy, e⟩ := N.fill.lands _ hx
    rw [N.inherit_rank _ hx]
    exact mem_erase.mpr ⟨lt.ne, Z.edge F hy pos e⟩
  · intro x hx y hy e
    exact mem_erase.mpr ⟨fun h => N.missing ⟨x, hx, y, e, h⟩, Z.edge F hx hy e⟩
  · intro j hj k hk ne
    have j' := mem_of_mem_erase hj
    have k' := mem_of_mem_erase hk
    exact N.toEdit.touch (lt_of_le_of_lt (Nat.zero_le _) (Z.age F j'))
      (lt_of_le_of_lt (Nat.zero_le _) (Z.age F k')) (Z.touch F j' k' ne)
  · exact fun _ hj => N.linked F hj

/-- The oldest relevant entry is not required. Dropping *any* missing
entry gives exactly one unit to every group allowed to expand. -/
theorem release (hx : x ∈ A) :
    (older (B.erase i) (s'.rank x)).card + 1 = (older B (s.rank (c x))).card := by
  have lt := (N.fill.lands _ hx).2.1
  rw [N.inherit_rank _ hx]
  have eq : older (B.erase i) (s.rank (c x)) = (older B (s.rank (c x))).erase i := by
    ext j
    simp only [older, mem_filter, mem_erase, and_assoc]
  rw [eq]
  exact card_erase_add_one (mem_filter.mpr ⟨N.entry, lt⟩)

/-- Concatenate a short new route to the old boundary route.
The exact decrease of available older entries pays for its cost. -/
theorem reserve (Z : Zone G s S B) (H : Buffered G l h d s) (hx : x ∈ A) :
    Reaches G l h d s' x (older (B.erase i) (s'.rank x)).card := by
  obtain ⟨p, hp, lp⟩ := N.route hx
  obtain ⟨pos, _, y, hy, e⟩ := N.fill.lands _ hx
  obtain ⟨q, hq, lq⟩ := H.reserve _ pos B (.inr ⟨y, Z.sub hy, e.symm, Z.bag _ hy⟩)
  rw [← N.release hx, Nat.cast_add, Nat.cast_one] at lq
  have hq' : Inside (s'.part x) q := by
    apply hq.mono
    rintro z ⟨hz, cz⟩
    have u := N.unchanged (pos.trans_eq hz.symm)
    exact ⟨u.1.trans (hz.trans (N.inherit_rank _ hx).symm),
      u.2.1.trans (cz.trans (N.inherit_center _ hx).symm)⟩
  unfold Reaches
  rw [N.inherit_center _ hx]
  exact ⟨_, hp.append hq', by rw [Signed.cost_append]; linarith only [lp, lq]⟩

end Grow

#print axioms Grow.route
#print axioms Grow.old
#print axioms Grow.linked
#print axioms Grow.frame
#print axioms Grow.release
#print axioms Grow.reserve

end GNRS.Steiner
