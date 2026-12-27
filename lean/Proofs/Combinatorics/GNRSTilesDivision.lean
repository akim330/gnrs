import Proofs.Combinatorics.GNRSTilesBisection

/-!
# Three tiles from two internal positions

Cut at i, then at j in the remaining right-hand ladder. Keep the
complete bisections, making the exact path, order and intersection
calculations reusable. The original flanks are the left side of
the first tile and the right side of the third tile.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set
open GNRS.Strip (Corners)

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y  : List V} {a b c x y z w : V}
  {S T D K F : Set V} {d : Corners V}
  {l r i j t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

/-- Two cuts in order, applied to the actual surviving graph. -/
structure Division (G : SimpleGraph V) (S : Set V) (d : Corners V)
    (l r i j : ℕ) (pin : Bool → ℕ → V) (bar : ℕ → Set V) where
  li : l < i
  ij : i < j
  jr : j < r
  first : Bisection G S d l r i pin bar
  second : Bisection G first.B (first.site.right first.M) i r j pin bar

theorem Ladder.divide [Finite V] (R : Ladder G S d l r pin bar)
    (li : l < i) (ij : i < j) (jr : j < r) :
    Nonempty (Division G S d l r i j pin bar) := by
  obtain ⟨a⟩ := R.bisect li (ij.trans jr)
  obtain ⟨b⟩ := a.right.bisect ij jr
  exact ⟨li,ij,jr,a,b⟩

namespace Division
variable (E : Division G S d l r i j pin bar)

/-- The three supports and their inherited bank interiors. -/
abbrev A := E.first.A
abbrev B := E.second.A
abbrev C := E.second.B
abbrev U₀ := E.first.site.UL
abbrev U₁ := E.second.site.UL
abbrev U₂ := E.second.site.UR
abbrev O₀ := E.first.site.OL
abbrev O₁ := E.second.site.OL
abbrev O₂ := E.second.site.OR

/-- Both new paths run from the upper pin to the lower pin. -/
abbrev P := E.first.M
abbrev Q := E.second.M
abbrev leftPath := Depth.segment (pin true i) E.P (pin false i)
abbrev rightPath := Depth.segment (pin true j) E.Q (pin false j)

/-- The same normalized orientation on all three rectangles. -/
abbrev leftBox : Corners V :=
  ⟨d.a,E.U₀,pin true i,E.P,pin false i,E.O₀,d.r,d.N⟩
abbrev middleBox : Corners V :=
  ⟨pin true i,E.U₁,pin true j,E.Q,pin false j,E.O₁,pin false i,E.P.reverse⟩
abbrev rightBox : Corners V :=
  ⟨pin true j,E.U₂,d.b,d.W,d.c,E.O₂,pin false j,E.Q.reverse⟩

theorem upper : d.U = E.U₀ ++ pin true i :: (E.U₁ ++ pin true j :: E.U₂) :=
  E.first.site.upper.trans (congrArg (fun h => E.U₀ ++ pin true i :: h) E.second.site.upper)

theorem lower : d.O = E.O₂ ++ pin false j :: (E.O₁ ++ pin false i :: E.O₀) := by
  have e : E.first.site.OR = E.O₂ ++ pin false j :: E.O₁ := E.second.site.lower
  rw [E.first.site.lower,e,List.append_assoc,List.cons_append]

theorem left : Ladder G E.A E.leftBox l i pin bar := E.first.left
theorem middle : Ladder G E.B E.middleBox i j pin bar := E.second.left
theorem right : Ladder G E.C E.rightBox j r pin bar := E.second.right

theorem left_line : Line G (pin true i) (pin false i) E.leftPath := E.first.line
theorem right_line : Line G (pin true j) (pin false j) E.rightPath := E.second.line

theorem patches [Finite V] :
    ∃ F₀ F₁ F₂, Disc.Patch G E.A E.leftBox.rim F₀ ∧
      Disc.Patch G E.B E.middleBox.rim F₁ ∧ Disc.Patch G E.C E.rightBox.rim F₂ := by
  obtain ⟨F₀,a⟩ := E.left.patch
  obtain ⟨F₁,b⟩ := E.middle.patch
  obtain ⟨F₂,c⟩ := E.right.patch
  exact ⟨F₀,F₁,F₂,a,b,c⟩

#print axioms Division
#print axioms Ladder.divide
#print axioms A
#print axioms B
#print axioms C
#print axioms U₀
#print axioms U₁
#print axioms U₂
#print axioms O₀
#print axioms O₁
#print axioms O₂
#print axioms P
#print axioms Q
#print axioms leftPath
#print axioms rightPath
#print axioms leftBox
#print axioms middleBox
#print axioms rightBox
#print axioms upper
#print axioms lower
#print axioms left
#print axioms middle
#print axioms right
#print axioms left_line
#print axioms right_line
#print axioms patches

end Division
end GNRS.Tiles
