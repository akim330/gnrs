import Proofs.Combinatorics.GNRSStripRails

/-!
# The deletion set misses a prescribed number of outer rows

Three simultaneous contacts of a protected vertex would give
two tests ending on the same bank. The intermediate guards then
rule them out. Thus no paid vertex lies on or outside any clean
row with room for a deeper guard fence.
-/

noncomputable section
open scoped Classical
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p w h k} {m : Marks M R} {W : Blocks w q}
    {i j l : Fin q} {A B : List V} {x y : V} {e rev : Bool} {o : Fin n}
    {f : Fin w → Fin n}


namespace Approach
variable {Z : Finset V} (u : Approach s m e o f rev B)
include u

theorem protected_region (fl : M.Flanked W Z i) (test : Receives s m)
    (lo : a+1 < t) (hi : t < c)
    (free : Disjoint (nodes (U.wheel t).rim) (Z : Set V)) :
    Disjoint (s.openSide t) (M.pay W Z i : Set V) := by
  apply Set.disjoint_left.mpr
  intro x start paid
  obtain ⟨xZ,adj⟩ := Finset.mem_filter.mp paid
  obtain ⟨j,mono,h⟩ := fl.earlier x xZ adj
  have contact (r) := u.arrive (by omega : a < t) hi (h r).1 free test xZ start (h r).2.1
  obtain ⟨p,first⟩ := contact 1
  obtain ⟨q,next⟩ := contact 3
  obtain ⟨r,last⟩ := u.arrive (by omega) hi fl.toQuiet free test xZ start adj
  have pair : p = q ∨ p = r ∨ q = r := by cases p <;> cases q <;> cases r <;> decide
  have zero : j 0 < j 1 := mono (by decide)
  have one : j 1 < j 2 := mono (by decide)
  have two : j 2 < j 3 := mono (by decide)
  have three : j 3 < j 4 := mono (by decide)
  rcases pair with rfl|rfl|rfl
  · exact Landing.impossible lo hi (h 0).1 (h 2).1 zero one two first next
  · exact Landing.impossible lo hi (h 0).1 (h 2).1 zero one (h 2).2.2 first last
  exact Landing.impossible lo hi (h 2).1 (h 4).1 two three (h 4).2.2 next last

end Approach

namespace Survey
variable {Z : Finset V} (s : Survey U S K a c)
include s

/-- The interval a+2 through a+2+|Z| has a row free of Z. -/
lemma clear_row {r : ℕ} (depth : a+Z.card+3+r ≤ c) :
    ∃ t, a+1 < t ∧ t+r < c ∧ Disjoint (nodes (U.wheel t).rim) (Z : Set V) := by
  classical
  by_contra! bad
  let lev (i : Fin (Z.card+1)) := a+2+i.val
  have hit (i) : ∃ x : V, x ∈ nodes (U.wheel (lev i)).rim ∧ x ∈ Z :=
    Set.not_disjoint_iff.mp (bad (lev i) (by unfold lev; omega) (by unfold lev; omega))
  choose x m h using hit
  have inj : Function.Injective x := by
    intro i j eq
    by_contra ne
    have := s.size
    have sep := U.apart (lev i) (by unfold lev; omega) (lev j) (by unfold lev; omega)
      (by unfold lev; omega)
    exact Set.disjoint_left.mp sep (m i) (eq.symm ▸ m j)
  have sub : Finset.univ.image x ⊆ Z := by
    intro v t
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp t
    exact h i
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at count
  omega

end Survey

/-- The entire outer graph on the protected side, including
the chosen defining circuit, is free of actual deletions. -/
def Protected (s : Survey U S K a c) (Z : Set V) (r : ℕ) : Prop :=
  ∃ t, a+1 < t ∧ t+r < c ∧ Disjoint (s.openSide t ∪ nodes (U.wheel t).rim) Z

lemma Protected.band {r : ℕ} (g : Protected s Z r) : Disjoint (U.band (c-r) r) Z := by
  obtain ⟨t,lo,hi,h⟩ := g
  apply h.mono_left
  rintro x (⟨u,l,b,m⟩|⟨u,l,b,j,m⟩)
  · exact .inl (s.side (by omega) (by omega) (by omega) m)
  exact .inl (s.later _ (by omega) (by omega) (.inr ⟨u,by omega,by omega,j,m⟩))

lemma Protected.rim {r : ℕ} (g : Protected s Z r) :
    Disjoint (nodes (U.wheel c).rim) Z := by
  obtain ⟨t,lo,hi,h⟩ := g
  apply h.mono_left
  exact fun _ m => .inl (s.side (by omega) (by omega) le_rfl m)

theorem Approach.protect {Z : Finset V} (u : Approach s m e o f rev B)
    (fl : M.Flanked W Z i) (test : Receives s m) {r : ℕ} (depth : a+Z.card+3+r ≤ c) :
    Protected s (M.pay W Z i) r := by
  obtain ⟨t,lo,hi,free⟩ := s.clear_row depth
  exact ⟨t,lo,hi,Set.disjoint_union_left.mpr
    ⟨u.protected_region fl test lo (by omega) free,free.mono_right (M.paid W Z i)⟩⟩

#print axioms Approach.protected_region
#print axioms Survey.clear_row
#print axioms Protected
#print axioms Protected.band
#print axioms Protected.rim
#print axioms Approach.protect
end GNRS.Strip
