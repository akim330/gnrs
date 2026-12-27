import Proofs.Combinatorics.GNRSFlatTarget
import Proofs.Combinatorics.GNRSDiscTorso

/-!
# Four boundary cells in a cylindrical grid

Color a nonempty set of cells, none in the first row. Suppose a
colored cell is not in the last row. The uncolored boundary has
at least four cells. Look above the chosen cell and along the two
neighboring columns. From the cell immediately below, step twice
to the right before going up. This fourth route avoids the other
three, including when the column count is four.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set

variable {V : Type*} {n p : ℕ} {G H : SimpleGraph V} {M : Grid.Model H n}
  {D K S C : Set V} {f : Fin p → V} {x y : V} {i j l : Fin n}

namespace Boundary

/-- One step to the right in a cyclic row. -/
def Next (j l : Fin n) : Prop :=
  j.val + 1 = l.val ∨ j.val + 1 = n ∧ l.val = 0

lemma consecutive (hn : 4 ≤ n) (j : Fin n) :
    ∃ a b c, Next a j ∧ Next j b ∧ Next b c ∧
      j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let a : Fin n := ⟨if j.val = 0 then n-1 else j.val-1,by split <;> omega⟩
  let b : Fin n := ⟨if j.val+1 = n then 0 else j.val+1,by split <;> omega⟩
  let c : Fin n := ⟨if b.val+1 = n then 0 else b.val+1,by split <;> omega⟩
  refine ⟨a,b,c,?_⟩
  have ra : a.val = if j.val = 0 then n-1 else j.val-1 := rfl
  have rb : b.val = if j.val+1 = n then 0 else j.val+1 := rfl
  have rc : c.val = if b.val+1 = n then 0 else b.val+1 := rfl
  unfold Next
  split_ifs at ra rb rc <;> omega

/-- Any neighbor of a colored cell is either colored or marked.
Extra marks are allowed. -/
structure Coloring (inside mark : Fin n → Fin n → Prop) : Prop where
  top : ∀ i j, i.val = 0 → ¬inside i j
  vertical : ∀ i j k, i.val + 1 = k.val ∨ k.val + 1 = i.val →
    inside i j → inside k j ∨ mark k j
  right : ∀ i j k, Next j k → inside i j → inside i k ∨ mark i k
  left : ∀ i j k, Next k j → inside i j → inside i k ∨ mark i k

variable {P Q : Fin n → Fin n → Prop}

lemma Coloring.above (h : Coloring P Q) (a : P i j) : ∃ k < i, Q k j := by
  induction t : i.val using Nat.strong_induction_on generalizing i with
  | ind n' ih =>
    have ne : i.val ≠ 0 := fun u => h.top i j u a
    let k : Fin n := ⟨i.val-1,by omega⟩
    have val : k.val = i.val-1 := rfl
    have lt : k < i := by omega
    rcases h.vertical _ _ k (.inr (by omega)) a with b|b
    · obtain ⟨l,p,q⟩ := ih k.val (by omega) b rfl
      exact ⟨l,p.trans lt,q⟩
    exact ⟨k,lt,b⟩

lemma Coloring.up (h : Coloring P Q) (a : P i j ∨ Q i j) :
    ∃ k ≤ i, Q k j := by
  rcases a with a|a
  · obtain ⟨k,t,u⟩ := h.above a
    exact ⟨k,t.le,u⟩
  exact ⟨i,le_rfl,a⟩

lemma Coloring.four (h : Coloring P Q) (hn : 4 ≤ n)
    (a : P i j) (space : i.val + 1 < n) :
    3 < {z : Fin n × Fin n | Q z.1 z.2}.ncard := by
  obtain ⟨l,r,s,lj,jr,rs,jl,jr',js,lr,ls,rs'⟩ := consecutive hn j
  obtain ⟨u,ui,qu⟩ := h.above a
  obtain ⟨v,vi,qv⟩ := h.up (h.left _ _ _ lj a)
  obtain ⟨w,wi,qw⟩ := h.up (h.right _ _ _ jr a)
  let k : Fin n := ⟨i.val+1,space⟩
  have lt : i < k := Nat.lt_succ_self _
  have extra : ∃ x y, Q x y ∧ (i < x ∨ y = s) := by
    rcases h.vertical _ _ k (.inl rfl) a with b|b
    · rcases h.right _ _ _ jr b with c|c
      · obtain ⟨x,_,q⟩ := h.up (h.right _ _ _ rs c)
        exact ⟨x,s,q,.inr rfl⟩
      exact ⟨k,r,c,.inl lt⟩
    exact ⟨k,j,b,.inl lt⟩
  obtain ⟨x,y,q,good⟩ := extra
  apply (Set.three_lt_ncard_iff (Set.toFinite _)).mpr
  refine ⟨(u,j),(v,l),(w,r),(x,y),qu,qv,qw,q,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [ne_eq,Prod.mk.injEq] <;> omega


#print axioms Next
#print axioms consecutive
#print axioms Coloring
#print axioms Coloring.above
#print axioms Coloring.up
#print axioms Coloring.four

end Boundary
end GNRS.Flat
