module

public import Proofs.Combinatorics.GNRSWidthDuo

/-!
# Simultaneous common-bag launches

At one incoming interface several scales can become active at once.
Launch them on copies of the same interface. At each launch protect all
other active names, including the temporary name when present. The new
test reads fixed columns. Completed tests and all still-needed fixed
columns persist through the remaining launches.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Width.Plot
open Finset

variable {X : Type*} [PseudoMetricSpace X] [Fintype X] {K : Type}
  {A : Set X} {π : X → X} {H R : X → ℝ} {k m r : ℕ} {M β γ : ℝ}
  {C : Setup k m r M β γ} {T : Room H}

/-- Reverse assembly through all launches at a single station.
The choice of slots may depend on the arriving deck. The sets of
names and all fresh laws are fixed in advance. -/
theorem batch (P : Plot K C T)
    (S : Station dist H R A P.face π k m M β)
    (F : K → Trial (X → ℝ)) (free : ∀ i, (F i).All (Free dist P.face))
    (live new : Finset K) (cap : live.card ≤ r) (sub : new ⊆ live) :
    ∃ Q : Plot K C T, Q.face = P.face ∧ Q.region = P.region ∧ P.Passes Q ∧
      (∀ i ∈ live, i ∉ new → P.Holds Q i) ∧
      ∀ i ∈ new, ∀ x y, P.Fixed i x → P.Fixed i y →
        ∀ s p : ℝ, 0 < s → s ≤ T.size →
          (∀ h0, Prepared dist H h0 C.a →
            p ≤ (F i).chance (PairTest h0 C.a P.face x y s)) →
          Q.Earn x (some y) (p*s) := by
  induction new using Finset.induction_on with
  | empty =>
    exact ⟨P,rfl,rfl,.refl _,fun i _ _ => .refl _ _,fun _ h => False.elim (notMem_empty _ h)⟩
  | @insert i rest fresh ih =>
    obtain ⟨Q,face,region,passes,holds,tests⟩ :=
      ih (fun j hj => sub (mem_insert_of_mem hj))
    let O : Q.Offer i (live.erase i) (F i) :=
      { cap := (card_le_card (erase_subset _ _)).trans cap
        fresh := notMem_erase _ _
        anchors := A
        scales := R
        pin := π
        station := by rw [face]; exact S
        free := by rw [face]; exact free i }
    refine ⟨O.launch,face,region,passes.trans O.passes,?_,?_⟩
    · intro j hj old
      have ne : j ≠ i := fun eq => old (mem_insert.mpr (Or.inl eq))
      have no : j ∉ rest := fun h => old (mem_insert_of_mem h)
      exact (holds j hj no).trans (O.holds (mem_erase.mpr ⟨ne,hj⟩))
    intro j hj x y hx hy s p pos small test
    rcases mem_insert.mp hj with eq | h
    · subst j
      have here := holds i (sub (mem_insert_self _ _)) fresh
      apply O.pair (here.fixed hx) (here.fixed hy) pos small
      rw [face]
      exact test
    exact O.passes.earn (tests j h x y hx hy s p pos small test)

end GNRS.Width.Plot
