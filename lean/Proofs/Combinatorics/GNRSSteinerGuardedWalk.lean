import Proofs.Combinatorics.GNRSSteinerConstruct
import Proofs.Combinatorics.GNRSSteinerRoute

/-!
# The oldest group on a short walk

Choose the largest rank represented on the walk. All its occurrences
have cluster centers within the packing range. Moreover every point
has that rank in its bag. These two facts replace the partition-tree
arguments in the shortcut construction.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {s : Stage V} {S : Set V} {a d : ℝ} {h : ℕ}
  {x y v w : V}

/-- Extract a subwalk between any two visited points, reversing it
when necessary. -/
theorem subroute (hl : Lengths G l) {p : G.Walk x y} (hp : Inside S p)
    (hv : v ∈ p.support) (hw : w ∈ p.support) :
    ∃ q : G.Walk v w, Inside S q ∧ Signed.cost l q ≤ Signed.cost l p := by
  obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
  rw [Walk.mem_support_append_iff] at hw
  rcases hw with hw | hw
  · obtain ⟨u, t, rfl⟩ := Walk.mem_support_iff_exists_append.mp hw
    exact ⟨_, hp.prefix.suffix.reverse, by
      rw [hl.cost_reverse, Signed.cost_append, Signed.cost_append]
      linarith only [hl.cost_nonneg u, hl.cost_nonneg r]⟩
  · obtain ⟨u, t, rfl⟩ := Walk.mem_support_iff_exists_append.mp hw
    exact ⟨_, hp.suffix.prefix, by
      rw [Signed.cost_append, Signed.cost_append]
      linarith only [hl.cost_nonneg q, hl.cost_nonneg t]⟩

namespace Full
variable (F : Full G l h d s)
include F

theorem center (x : V) : ∃ p : G.Walk x (s.center x), Inside (s.part x) p ∧
    Signed.cost l p ≤ radius h d := by
  obtain ⟨p, hp, lp⟩ := F.reserve _ (F.positive x) ∅ (.inl rfl)
  exact ⟨p, hp, by simpa [older] using lp⟩

/-- A cluster has strong diameter at most twice the radius. -/
theorem within (hl : Lengths G l) (e : s.center x = s.center y) :
    ∃ p : G.Walk x y, Inside {z | s.center z = s.center x} p ∧
      Signed.cost l p ≤ 2 * radius h d := by
  obtain ⟨p, hp, lp⟩ := F.center x
  have hy : ∃ q : G.Walk y (s.center x), Inside (s.part y) q ∧
      Signed.cost l q ≤ radius h d := by rw [e]; exact F.center y
  obtain ⟨q, hq, lq⟩ := hy
  refine ⟨p.append q.reverse, ?_, ?_⟩
  · exact (hp.mono (fun _ h => h.2)).append
      (hq.reverse.mono (fun _ h => h.2.trans e.symm))
  · rw [Signed.cost_append, hl.cost_reverse]
    linarith

theorem same_route (hl : Lengths G l) (diam : 2 * radius h d ≤ a)
    (e : s.center x = s.center y) : Route G l s.center a 1 x y := by
  obtain ⟨p, hp, lp⟩ := F.within hl e
  exact ⟨p, {s.center x}, by simpa using (lp.trans diam), by simp,
    fun z hz => mem_singleton.mpr (hp z hz)⟩

/-- The oldest rank occurs in the bag of every point on the walk. -/
theorem mandatory (hl : Lengths G l) {p : G.Walk x y} (hp : Inside (s.below (s.rank v)) p)
    (lp : Signed.cost l p ≤ d) (hv : v ∈ p.support) (hw : w ∈ p.support) :
    s.rank v ∈ s.bag w := by
  obtain ⟨q, hq, lq⟩ := subroute hl hp hw hv
  exact F.guard _ (F.positive v) w v q hq (lq.trans lp) (.inl rfl)

/-- The initial and final center routes remain in the group of
highest rank, so the full concatenation lies in its permitted domain. -/
theorem centers_close (hl : Lengths G l) (e : s.rank w = s.rank v)
    (p : G.Walk v w) (hp : Inside (s.below (s.rank v)) p) (lp : Signed.cost l p ≤ d) :
    ∃ q : G.Walk (s.center v) (s.center w), Inside (s.below (s.rank v)) q ∧
      Signed.cost l q ≤ 2 * radius h d + d := by
  obtain ⟨u, hu, lu⟩ := F.center v
  obtain ⟨t, ht, lt⟩ := F.center w
  refine ⟨(u.reverse.append p).append t, ?_, ?_⟩
  · exact ((hu.reverse.mono (fun _ h => h.1.le)).append hp).append
      (ht.mono (fun _ h => (h.1.trans e).le))
  · rw [Signed.cost_append, Signed.cost_append, hl.cost_reverse]
    linarith only [lu, lt, lp]

/-- Only boundedly many distinct names of the oldest group can
occur on a short walk. -/
theorem cover (hl : Lengths G l) {p : G.Walk x y} (hp : Inside (s.below (s.rank v)) p)
    (lp : Signed.cost l p ≤ d) (hv : v ∈ p.support) :
    ∃ I : Finset V, I.card ≤ packing h ∧
      ∀ z ∈ p.support, s.rank z = s.rank v → s.center z ∈ I := by
  obtain ⟨I, cnt, pack⟩ := F.pack _ (F.positive v)
  refine ⟨I, cnt, fun z hz e => ?_⟩
  obtain ⟨u, hu, lu⟩ := subroute hl hp hv hz
  obtain ⟨q, hq, lq⟩ := F.centers_close hl e u hu (lu.trans lp)
  exact pack z e q hq lq

end Full

#print axioms subroute
#print axioms Full.center
#print axioms Full.within
#print axioms Full.same_route
#print axioms Full.mandatory
#print axioms Full.centers_close
#print axioms Full.cover

end GNRS.Steiner
