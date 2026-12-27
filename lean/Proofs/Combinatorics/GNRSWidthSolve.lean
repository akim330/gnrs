import Proofs.Combinatorics.GNRSWidthBundle

/-!
# Simultaneous realization of local scheduling rules

The local rule starts with a procedure whose face is the
current bag. Its output is exposed to the parent. Process bags
in decreasing index order so that the entire family of child
procedures already exists when applying each rule.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly SimpleGraph Finset Relation

namespace Branch

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {D : Decomposition G n}
  {b c d j : Fin (n+1)} {s : Finset (Fin (n+1))}

variable [PseudoMetricSpace V] [Fintype V]
  {H : V → ℝ} {k m r : ℕ} {M β γ : ℝ}
  {C : Setup k m r M β γ} {T : Room H} {K : Type} {P Q : Plot K C T}
  {F : Fin (n+1) → Plot K C T}


variable {localData : Fin (n+1) → Plot K C T → Plot K C T → Prop}


/-- One completed transition, with additional assertions chosen
by the particular schedule. -/
structure Done (D : Decomposition G n)
    (localData : Fin (n+1) → Plot K C T → Plot K C T → Prop)
    (F : Fin (n+1) → Plot K C T) (b : Fin (n+1)) (P : Plot K C T) : Prop where
  raw : Bundle D b (children D b) F P
  fit : Fit D b (F b)
  pass : P.Passes (F b)
  schedule : localData b P (F b)

theorem Done.update (h : Done D localData F b P) (lt : c < b) (Q : Plot K C T) :
    Done D localData (Function.update F c Q) b P := by
  have off : c ∉ children D b := fun e => lt.not_gt (child_iff.mp e).lt
  refine ⟨h.raw.update off _,?_,?_,?_⟩
  · rw [Function.update_of_ne lt.ne']
    exact h.fit
  · rw [Function.update_of_ne lt.ne']
    exact h.pass
  · rw [Function.update_of_ne lt.ne']
    exact h.schedule

/-- A local rule needs only the incoming face. -/
def Rules (D : Decomposition G n)
    (localData : Fin (n+1) → Plot K C T → Plot K C T → Prop) :=
  ∀ b (P : Plot K C T), P.face = D.bag b → ∃ Q : Plot K C T, Q.region = P.region ∧
    (b ≠ 0 → Q.face = D.input b) ∧ P.Passes Q ∧ localData b P Q

theorem solve_part (rules : Rules D localData) (s : Finset (Fin (n+1)))
    (closed : ∀ b ∈ s, ∀ c, b < c → c ∈ s) :
    ∃ F, ∀ b ∈ s, ∃ P, Done D localData F b P := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let b := s.min' hs
      have hb : b ∈ s := s.min'_mem hs
      have later (c : Fin (n+1)) (hc : c ∈ s.erase b) : b < c :=
        lt_of_le_of_ne (s.min'_le c (mem_erase.mp hc).2) (mem_erase.mp hc).1.symm
      have close : ∀ d ∈ s.erase b, ∀ c, d < c → c ∈ s.erase b := by
        intro d hd c lt
        exact mem_erase.mpr ⟨((later d hd).trans lt).ne',
          closed d (mem_erase.mp hd).2 c lt⟩
      obtain ⟨F,ready⟩ := ih (s.erase b) (erase_ssubset hb) close
      have kids (c : Fin (n+1)) (hc : c ∈ children D b) : Child D b c ∧ Fit D c (F c) := by
        have child := child_iff.mp hc
        have lt := child.lt
        obtain ⟨_,h⟩ := ready c (mem_erase.mpr ⟨lt.ne',closed _ hb _ lt⟩)
        exact ⟨child,h.fit⟩
      obtain ⟨P,raw⟩ := bundle D b _ F kids
      obtain ⟨Q,eq,face,pass,data⟩ := rules b P raw.face
      refine ⟨Function.update F b Q,?_⟩
      intro c hc
      by_cases same : c = b
      · subst c
        have off : b ∉ children D b := fun e => (lt_irrefl b) (child_iff.mp e).lt
        refine ⟨P,raw.update off _,?_,?_,?_⟩
        · rw [Function.update_self]
          exact ⟨eq.trans (raw.whole.trans (partial_all D b)),face⟩
        · rw [Function.update_self]
          exact pass
        · rw [Function.update_self]
          exact data
      have hmem := mem_erase.mpr ⟨same,hc⟩
      obtain ⟨R,h⟩ := ready c hmem
      exact ⟨R,h.update (later c hmem) Q⟩
    · refine ⟨fun b => Plot.start K C T (D.bag b),fun b hb => ?_⟩
      exact (hs ⟨b,hb⟩).elim

theorem solve (rules : Rules D localData) :
    ∃ F A : Fin (n+1) → Plot K C T, ∀ b, Done D localData F b (A b) := by
  obtain ⟨F,hF⟩ := solve_part rules univ (fun _ _ _ _ => mem_univ _)
  choose A hA using fun b => hF b (mem_univ _)
  exact ⟨F,A,hA⟩

#print axioms Done
#print axioms Done.update
#print axioms Rules
#print axioms solve_part
#print axioms solve

end Branch
end GNRS.Width
