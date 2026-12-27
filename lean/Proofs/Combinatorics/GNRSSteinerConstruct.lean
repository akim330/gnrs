import Proofs.Combinatorics.GNRSSteinerBirth
import Proofs.Combinatorics.GNRSSteinerGuard

/-!
# Completing the buffered construction

The free count strictly decreases whenever an edit makes an assignment.
In the exceptional case of an empty buffer, the same free component
has a strictly smaller bag. These two finite inductions avoid a bound
on the number of recursive calls in different connected components.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {s : Stage V} {S : Set V} {B : Finset ℕ} {d : ℝ} {h : ℕ}

/-- In a full buffered assignment the groups are all positive. -/
structure Full (G : SimpleGraph V) (l : V → V → ℝ) (h : ℕ) (d : ℝ) (s : Stage V) :
    Prop extends Buffered G l h d s where
  positive : ∀ x, 0 < s.rank x

/-- Initial data, also valid on the empty graph. -/
def empty (V : Type*) : Stage V := ⟨fun _ => 0, id, fun _ => ∅⟩

theorem empty_buffered (G : SimpleGraph V) (l : V → V → ℝ) (h : ℕ) (d : ℝ) :
    Buffered G l h d (empty V) := by
  constructor
  · constructor
    · simp [empty]
    · simp [empty]
    · simp [empty]
    · exact fun _ _ _ _ _ => rfl
    · simp [empty]
    · simp [empty]
    · intro i hi
      simp [Area, empty, hi.ne]
  · intro i hi x y p hp lp ay
    simp [empty, Stage.accepts, hi.ne] at ay
  · simp [empty]
  · simp [empty]

variable [Fintype V]

/-- Keep dropping unseen groups at the current component until
either a buffer consumes at least one point or a group is born. -/
theorem Zone.progress (Z : Zone G s S B) (H : Buffered G l h d s)
    (hl : Lengths G l) (hd : 0 < d) (ex : ¬ Minor (⊤ : SimpleGraph (Fin h)) G) :
    ∃ s' : Stage V, Buffered G l h d s' ∧ s'.count < s.count := by
  induction B using Finset.strongInductionOn generalizing s with
  | _ B ih =>
    by_cases all : ∀ i ∈ B, Sees G s S i
    · exact Z.birth H hl hd ex all
    push Not at all
    obtain ⟨i, hi, miss⟩ := all
    obtain ⟨s', H', dec | ⟨le, Z'⟩⟩ := Z.grow H hl hd hi miss
    · exact ⟨s', H', dec⟩
    obtain ⟨s'', H'', lt⟩ := ih _ (erase_ssubset hi) Z' H'
    exact ⟨s'', H'', lt.trans_le le⟩

/-- Any buffered stage can be completed, since the number of
unassigned points decreases strictly after one or more edits. -/
theorem Buffered.complete (H : Buffered G l h d s) (hl : Lengths G l) (hd : 0 < d)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin h)) G) :
    ∃ s' : Stage V, Full G l h d s' := by
  suffices ∀ n, s.count ≤ n → ∃ s' : Stage V, Full G l h d s' from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro hn
    by_cases done : ∀ x, 0 < s.rank x
    · exact ⟨s, H, done⟩
    push Not at done
    obtain ⟨x, hx⟩ := done
    have free : x ∈ s.free := Nat.eq_zero_of_le_zero hx
    obtain ⟨s', H', lt⟩ := (H.zone free).progress H hl hd ex
    exact ih s'.count (lt.trans_le hn) H' le_rfl

/-- The construction applies to arbitrary graphs excluding the clique,
including disconnected graphs and graphs with isolated vertices. -/
theorem construct (hl : Lengths G l) (hd : 0 < d)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin h)) G) :
    ∃ s : Stage V, Full G l h d s :=
  (empty_buffered G l h d).complete hl hd ex

#print axioms empty_buffered
#print axioms Zone.progress
#print axioms Buffered.complete
#print axioms construct

end GNRS.Steiner
