import Proofs.Combinatorics.GNRSStripArc

/-!
# Turning alternating contacts into opposite-bank contacts

Four contacts split between the banks as 4+0, 3+1, 2+2, 1+3 or 0+4.
In the extreme cases turn the outermost contacts round both ends.
For three contacts on a bank only the one nearest the right spare
bar has to move. For two on each bank the crossing is already in
the required form.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set

variable {V : Type*} {m : ℕ} {G : SimpleGraph V} {J D P Q : Set V} {g : Fin m → V}
  {A B : ℕ → Set V} {L R : ℕ} {i j k l : Fin m}

/-- A rank can be read at either copy of the left spare bar. -/
def Span.sees (X : Span) (n r : ℕ) : Prop :=
  X.holds r ∨ (r = 0 ∧ X.holds n) ∨ (r = n ∧ X.holds 0)

/-- Extension intervals for the four distinct gates. The two
opposite pairs must be disjoint. The last condition specifies
which pair will start at the earlier upper contact. -/
def Planned (n t i j k l : ℕ) (X Y Z W : Span) :=
  X.holds i ∧ Y.holds j ∧ Z.holds k ∧ W.holds l ∧
  X.hi ≤ n ∧ Y.hi ≤ n ∧ Z.hi ≤ n ∧ W.hi ≤ n ∧
  X.Apart Y n ∧ X.Apart W n ∧ Z.Apart Y n ∧ Z.Apart W n ∧
  ∃ a b c d, a < b ∧ b ≤ t ∧ t ≤ c ∧ c < d ∧ d ≤ n ∧
    ((X.sees n a ∧ Y.sees n b ∧ Z.sees n c ∧ W.sees n d) ∨
      (Y.sees n a ∧ Z.sees n b ∧ W.sees n c ∧ X.sees n d) ∨
      (W.sees n a ∧ X.sees n b ∧ Y.sees n c ∧ Z.sees n d))

theorem plan {n t i j k l : ℕ}
    (start : 0 < i) (ij : i < j) (jk : j < k) (kl : k < l) (stop : l < n)
    (au : i ≠ t) (bu : j ≠ t) (cu : k ≠ t) (du : l ≠ t)
    (pos : 0 < t) (lt : t < n) : ∃ X Y Z W, Planned n t i j k l X Y Z W := by
  -- All four contacts above. The lower ones come from the spare bars.
  by_cases allUp : l < t
  · refine ⟨⟨0,i⟩,⟨j,j⟩,⟨k,k⟩,⟨l,t⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      j,k,t,n,?_,?_,?_,?_,?_,.inr (.inl ?_)⟩ <;>
      (try simp only [Span.Apart,Span.sees,Span.holds,true_and]) <;> intros <;> omega
  -- All four contacts below. The upper ones come from the spare bars.
  by_cases allDown : t < i
  · refine ⟨⟨t,i⟩,⟨j,j⟩,⟨k,k⟩,⟨l,n⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      0,t,j,k,?_,?_,?_,?_,?_,.inr (.inr ?_)⟩ <;>
      (try simp only [Span.Apart,Span.sees,Span.holds,true_and]) <;> intros <;> omega
  -- The near-right lower contact can be extended to the upper bank.
  by_cases oneUp : t < j
  · refine ⟨⟨i,i⟩,⟨t,j⟩,⟨k,k⟩,⟨l,l⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      i,t,k,l,?_,?_,?_,?_,?_,.inl ?_⟩ <;>
      (try simp only [Span.Apart,Span.sees,Span.holds]) <;> intros <;> omega
  -- Or the near-right upper contact can be extended downward.
  by_cases oneDown : k < t
  · refine ⟨⟨i,i⟩,⟨j,j⟩,⟨k,t⟩,⟨l,l⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      i,j,t,l,?_,?_,?_,?_,?_,.inl ?_⟩ <;>
      (try simp only [Span.Apart,Span.sees,Span.holds]) <;> intros <;> omega
  -- In the balanced case no extension is necessary.
  refine ⟨⟨i,i⟩,⟨j,j⟩,⟨k,k⟩,⟨l,l⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    i,j,k,l,?_,?_,?_,?_,?_,.inl ?_⟩ <;>
    (try simp only [Span.Apart,Span.sees,Span.holds]) <;> intros <;> omega

#print axioms Span.sees
#print axioms Planned
#print axioms plan
end GNRS.Strip
