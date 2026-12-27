import Proofs.Combinatorics.GNRSChordBlocks

/-!
# Two diagonal contacts from one jump

In a block of four rungs, combine both strips at rung zero and use
them as the top left terminal. Similarly use both strips at rung two
for the bottom right terminal. The jump gives an edge between these
terminals after absorbing its exterior bridge, if needed. The two
strips at rung one stay separate and its rung supplies the edge
from bottom left to top right. All four terminals use only the
innermost layer and their own exterior bridge.
-/

noncomputable section
open scoped Classical
namespace GNRS.Bend.JumpBlocks
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {n q h : ℕ} {M : Family n}
  {o : Fin n} {f : Bool} {i j k c d r s : ℕ} {u v : Bool}

variable (S : JumpBlocks M o f q) (A : Annulus G M h)

/-- True denotes the top bank. Indices on each bank follow its
chosen orientation, which incorporates a possible twist. -/
def tile (u : Bool) (j r : ℕ) :=
  if u then A.strip S.X j r else A.strip S.Y j r

lemma tile_conn (u : Bool) (hj : j < 4*q) (hr : r ≤ 2*h) :
    (G.induce (S.tile A u j r)).Connected := by
  cases u
  · exact A.strip_conn S.Y (by omega) hr
  · exact A.strip_conn S.X (by omega) hr

lemma tile_horiz (u : Bool) (hj : j+1 < 4*q) (hr : r ≤ 2*h) :
    Touch G (S.tile A u j r) (S.tile A u (j+1) r) := by
  unfold tile
  split <;> exact A.strip_horiz _ (by omega) hr

lemma tile_vert (u : Bool) (j : ℕ) (hr : r < 2*h) :
    Touch G (S.tile A u j r) (S.tile A u j (r+1)) := by
  unfold tile
  split <;> exact A.strip_vert _ _ hr

lemma tile_dis (hj : j < 4*q) (hk : k < 4*q) (hr : r ≤ 2*h) (hs : s ≤ 2*h)
    (ne : u ≠ v ∨ j ≠ k ∨ r ≠ s) : Disjoint (S.tile A u j r) (S.tile A v k s) := by
  have sep : ∀ a b, a < 2*(2*q) → b < 2*(2*q) → clock o (S.X.mark a) < clock o (S.Y.mark b) :=
    fun a b ha hb => S.sep a b (by omega) (by omega)
  cases u <;> cases v
  · exact A.strip_dis S.Y (by omega) (by omega) hr hs (ne.resolve_left (by simp))
  · exact (A.strip_separate S.X S.Y sep (by omega) (by omega) hs hr).symm
  · exact A.strip_separate S.X S.Y sep (by omega) (by omega) hr hs
  · exact A.strip_dis S.X (by omega) (by omega) hr hs (ne.resolve_left (by simp))

/-- Both endpoint cells lie inside their own strips, so the rung
supplies a contact even when a strip starts before its endpoint. -/
lemma tile_rung (hj : j < 4*q) : Touch G (S.tile A true j 0) (S.tile A false j 0) := by
  obtain ⟨x,y,e,xlo,xhi,ylo,yhi⟩ := S.rung j hj
  exact (A.chord e).mono (fun _ h => ⟨x,xlo,xhi,h⟩) (fun _ h => ⟨y,ylo,yhi,h⟩)

lemma both_conn (hj : j < 4*q) : (G.induce (S.both A j)).Connected := by
  obtain ⟨x,hx,y,hy,e⟩ := S.tile_rung A hj
  exact connected_induce_union (S.tile_conn A true hj (Nat.zero_le _)).preconnected
    (S.tile_conn A false hj (Nat.zero_le _)).preconnected hx hy e

/-- The strip used for the vertical contact out of the innermost
layer. Columns 2i and 2i+1 use strips 4i and 4i+1 on the top bank,
and strips 4i+1 and 4i+2 on the bottom bank. -/
def anchor (u : Bool) (c : ℕ) := 4*(c/2) + c%2 + (if u then 0 else 1)

/-- The interface to later layers, with one terminal for each bank
and each of the 2q columns. -/
structure Ports where
  port : Bool → ℕ → Set V
  conn : ∀ u c, c < 2*q → (G.induce (port u c)).Connected
  dis : ∀ u v c d, c < 2*q → d < 2*q → u ≠ v ∨ c ≠ d → Disjoint (port u c) (port v d)
  fresh : ∀ u v c j r, c < 2*q → j < 4*q → 0 < r → r ≤ 2*h →
    Disjoint (port u c) (S.tile A v j r)
  sub : ∀ u c, c < 2*q → S.tile A u (anchor u c) 0 ⊆ port u c
  down : ∀ i, i < q → Touch G (port true (2*i)) (port false (2*i+1))
  up : ∀ i, i < q → Touch G (port false (2*i)) (port true (2*i+1))

variable {S A} {E : ℕ → Set V}

namespace Bridges

variable (br : S.Bridges A E)

/-- Retain the external bridge only if its use is necessary. -/
private def left (S : JumpBlocks M o f q) (A : Annulus G M h) (E : ℕ → Set V) (i : ℕ) :=
  if Touch G (S.both A (4*i)) (S.both A (4*i+2)) then S.both A (4*i)
  else S.both A (4*i) ∪ E i

include br in
private lemma left_ok (hi : i < q) :
    (G.induce (left S A E i)).Connected ∧ Touch G (left S A E i) (S.both A (4*i+2)) := by
  have c := S.both_conn A (j := 4*i) (by omega)
  by_cases miss : Touch G (S.both A (4*i)) (S.both A (4*i+2))
  · rw [show left S A E i = S.both A (4*i) from ite_eq_left miss]
    exact ⟨c,miss⟩
  · rw [show left S A E i = S.both A (4*i) ∪ E i from ite_eq_right miss]
    obtain ⟨con,⟨x,hx,y,hy,e⟩,out⟩ := (br.link i hi).resolve_left miss
    exact ⟨connected_induce_union c.preconnected con.preconnected hx hy e,
      out.mono Set.subset_union_right (Set.Subset.refl _)⟩

/-- The two off-diagonal terminals meet via rung one. The other
two terminals are the pieces prepared for the jump. -/
private def pad (S : JumpBlocks M o f q) (A : Annulus G M h) (E : ℕ → Set V)
    (u : Bool) (c : ℕ) :=
  if u then
    if c%2 = 0 then left S A E (c/2) else S.tile A true (anchor true c) 0
  else
    if c%2 = 0 then S.tile A false (anchor false c) 0 else S.both A (4*(c/2)+2)

lemma anchor_lt (u : Bool) (hc : c < 2*q) : anchor u c < 4*q := by
  unfold anchor
  split <;> omega

include br in
private lemma pad_conn (u : Bool) (hc : c < 2*q) : (G.induce (pad S A E u c)).Connected := by
  have ct := S.tile_conn A true (anchor_lt true hc) (Nat.zero_le _)
  have cb := S.tile_conn A false (anchor_lt false hc) (Nat.zero_le _)
  cases u <;> by_cases par : c%2 = 0
  · rw [show pad S A E false c = S.tile A false (anchor false c) 0 by simp [pad,par]]
    exact cb
  · rw [show pad S A E false c = S.both A (4*(c/2)+2) by simp [pad,par]]
    exact S.both_conn A (by omega)
  · rw [show pad S A E true c = left S A E (c/2) by simp [pad,par]]
    exact (br.left_ok (i := c/2) (by omega)).1
  · rw [show pad S A E true c = S.tile A true (anchor true c) 0 by simp [pad,par]]
    exact ct

private lemma pad_sub (u : Bool) (c : ℕ) : S.tile A u (anchor u c) 0 ⊆ pad S A E u c := by
  cases u <;> by_cases par : c%2 = 0
  · exact (show pad S A E false c = S.tile A false (anchor false c) 0 by simp [pad,par]).ge
  · have e : anchor false c = 4*(c/2)+2 := by simp [anchor]; omega
    rw [e]
    simp only [pad, Bool.false_eq_true, ↓reduceIte,par]
    exact Set.subset_union_right
  · have e : anchor true c = 4*(c/2) := by simp [anchor,par]
    rw [e]
    simp only [pad, ↓reduceIte,par,left]
    split
    · exact Set.subset_union_left
    · exact Set.subset_union_left.trans Set.subset_union_left
  · exact (show pad S A E true c = S.tile A true (anchor true c) 0 by simp [pad,par]).ge

/-- Only terminals with an even anchor use both banks. At anchor
4i+1 the two terminals stay on their respective banks. -/
private lemma locate {x : V} (hx : x ∈ pad S A E u c) :
    (∃ w, (w = u ∨ anchor u c % 2 = 0) ∧ x ∈ S.tile A w (anchor u c) 0) ∨
      (u = true ∧ c%2 = 0 ∧ x ∈ E (c/2)) := by
  cases u <;> by_cases par : c%2 = 0 <;> simp only [pad,par,Bool.false_eq_true,↓reduceIte] at hx
  · exact .inl ⟨false,.inl rfl,hx⟩
  · have e : anchor false c = 4*(c/2)+2 := by simp [anchor]; omega
    rw [e]
    rcases hx with a | a
    · exact .inl ⟨true,.inr (by omega),a⟩
    · exact .inl ⟨false,.inl rfl,a⟩
  · have e : anchor true c = 4*(c/2) := by simp [anchor,par]
    rw [e]
    have h : x ∈ S.both A (4*(c/2)) ∪ E (c/2) := by
      unfold left at hx
      split at hx
      · exact .inl hx
      · exact hx
    rcases h with (a | a) | a
    · exact .inl ⟨true,.inl rfl,a⟩
    · exact .inl ⟨false,.inr (by omega),a⟩
    · exact .inr ⟨rfl,par,a⟩
  · exact .inl ⟨true,.inl rfl,hx⟩

private lemma unique {w : Bool} (a : w = u ∨ anchor u c % 2 = 0)
    (b : w = v ∨ anchor v d % 2 = 0) (eq : anchor u c = anchor v d) : u = v ∧ c = d := by
  cases u <;> cases v <;> cases w <;> simp [anchor] at * <;> omega

include br in
private lemma off_tile (hi : i < q) (u : Bool) (hj : j < 4*q) (hr : r ≤ 2*h) :
    Disjoint (E i) (S.tile A u j r) := by
  cases u
  · exact (br.off _ _ _ hi hj hr).2
  · exact (br.off _ _ _ hi hj hr).1

include br in
private lemma pad_dis (hc : c < 2*q) (hd : d < 2*q) (ne : u ≠ v ∨ c ≠ d) :
    Disjoint (pad S A E u c) (pad S A E v d) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h := anchor_lt u hc
  have k := anchor_lt v hd
  rcases locate hx with ⟨w,a,b⟩ | ⟨a,par,b⟩ <;>
    rcases locate hy with ⟨w',a',b'⟩ | ⟨a',par',b'⟩
  · refine Set.disjoint_left.mp (S.tile_dis A h k (Nat.zero_le _) (Nat.zero_le _) ?_) b b'
    by_cases e : w = w'
    · subst w'
      right
      left
      intro eq
      obtain ⟨rfl,rfl⟩ := unique a a' eq
      simp at ne
    · exact .inl e
  · exact Set.disjoint_left.mp (br.off_tile (by omega) w h (Nat.zero_le _)) b' b
  · exact Set.disjoint_left.mp (br.off_tile (by omega) w' k (Nat.zero_le _)) b b'
  · have cd : c ≠ d := ne.resolve_left (not_not.mpr (a.trans a'.symm))
    exact Set.disjoint_left.mp (br.dis _ _ (by omega) (by omega) (by omega)) b b'

/-- A pair of terminals on each bank, with both diagonal edges. -/
def ports (br : S.Bridges A E) : S.Ports A where
  port := pad S A E
  conn _ _ hc := br.pad_conn _ hc
  dis _ _ _ _ hc hd ne := br.pad_dis hc hd ne
  fresh u v c j r hc hj pos hr := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases locate hx with ⟨w,_,a⟩ | ⟨_,_,a⟩
    · exact Set.disjoint_left.mp
        (S.tile_dis A (anchor_lt u hc) hj (Nat.zero_le _) hr (.inr (.inr pos.ne))) a hy
    · exact Set.disjoint_left.mp (br.off_tile (by omega) v hj hr) a hy
  sub u c _ := pad_sub u c
  down i hi := by
    have div : (2*i+1)/2 = i := by omega
    simp only [pad, Bool.false_eq_true, ↓reduceIte, show 2*i%2 = 0 by omega,
      show (2*i+1)%2 ≠ 0 by omega, div, show 2*i/2 = i by omega]
    exact (br.left_ok hi).2
  up i hi := by
    have eq : anchor false (2*i) = 4*i+1 := by simp [anchor]
    have eq' : anchor true (2*i+1) = 4*i+1 := by simp [anchor]; omega
    exact ((S.tile_rung A (j := 4*i+1) (by omega)).symm).mono
      (eq ▸ pad_sub false (2*i)) (eq' ▸ pad_sub true (2*i+1))

#print axioms tile
#print axioms tile_conn
#print axioms tile_horiz
#print axioms tile_vert
#print axioms tile_dis
#print axioms tile_rung
#print axioms both_conn
#print axioms anchor
#print axioms Ports
#print axioms left
#print axioms left_ok
#print axioms pad
#print axioms anchor_lt
#print axioms pad_conn
#print axioms pad_sub
#print axioms locate
#print axioms unique
#print axioms off_tile
#print axioms pad_dis
#print axioms ports

end Bridges
end GNRS.Bend.JumpBlocks
