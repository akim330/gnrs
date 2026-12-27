import Proofs.Combinatorics.GNRSStripBypass

/-!
# Common depth and bypass witnesses

Choose one deletion-free level for all the tests on a channel.
When the two banks belong to one wheel, every vertex charged to
the chosen window supplies a simple bypass with endpoints on
other windows and the original terminal legs preserved.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p w h k} {m : Marks M R} {W : Blocks w q}
    {i j l : Fin q} {A B : List V} {x y : V} {e rev : Bool} {o : Fin n}
    {f : Fin w → Fin n}


variable {Z : Finset V} {r : ℕ}

/-- One common level for the two exclusion and return arguments. -/
structure Dry (s : Survey U S K a c) (M : Belt G S p w h k)
    (W : Blocks w q) (Z : Finset V) (i : Fin q) (r t : ℕ) : Prop where
  low : a+1 < t
  space : t+r < c
  free : Disjoint (nodes (U.wheel t).rim) (Z : Set V)
  safe : Disjoint (s.openSide t) (M.pay W Z i : Set V)

lemma Dry.protected (h : Dry s M W Z i r t) : Protected s (M.pay W Z i) r :=
  ⟨t,h.low,h.space,Set.disjoint_union_left.mpr
    ⟨h.safe,h.free.mono_right (M.paid W Z i)⟩⟩

theorem Approach.dry (u : Approach s m e o f rev B) (fl : M.Flanked W Z i)
    (test : Receives s m) (depth : a+Z.card+3+r ≤ c) :
    ∃ t, Dry s M W Z i r t := by
  obtain ⟨t,lo,hi,free⟩ := s.clear_row depth
  exact ⟨t,lo,hi,free,u.protected_region fl test lo (by omega) free⟩

theorem Approach.bypass (u : Approach s m e o f rev B)
    (fl : M.Flanked W Z i) (test : Receives s m) (only : nodes (U.wheel c).rim = R)
    (dry : Dry s M W Z i r t) (paid : x ∈ M.pay W Z i) :
    Nonempty (Bypass U c m W Z i t x) := by
  classical
  obtain ⟨z,h⟩ := Finset.mem_filter.mp paid
  obtain ⟨j,_,a⟩ := fl.earlier x z h
  obtain ⟨l,good,meets,lt⟩ := fl.later x z h
  have begin := a 0
  have lo := dry.low
  have hi := dry.space
  have out := Set.disjoint_right.mp dry.safe paid
  obtain ⟨left⟩ := u.outer (by omega) (by omega) begin.1 dry.free test only z out begin.2.1
  obtain ⟨right⟩ := u.outer (by omega) (by omega) good dry.free test only z out meets
  exact ⟨⟨z,h.1,j 0,l,begin.2.2,lt,begin.1,good,left,right⟩⟩

namespace Charged

variable {m : Marks M (nodes (U.wheel c).rim)} {N : Bend.Family n}
    {C : Bend.Row N o w} {Q : Bend.Chord n → Set V} {b v : ℕ}
    {d₀ : Corners V} {S₀ T₀ : Set V} {X Y : List V} {F : Set (List V)}

/-- The same deletion-free circuit works for every bypass. -/
theorem witnesses (h : Charged m W Z i b v d₀ S₀ T₀ X Y F) (wheel : OnWheel s m C Q rev)
    (depth : a+2*Mesh.jumpCost p+3+r ≤ c) :
    ∃ t, Dry s M W Z i r t ∧ ∀ x ∈ M.pay W Z i, Nonempty (Bypass U c m W Z i t x) := by
  obtain ⟨_,u⟩ := wheel.joined.upper
  obtain ⟨t,g⟩ := u.dry h.flanked wheel.receives
    (by have := h.small; omega : a+Z.card+3+r ≤ c)
  exact ⟨t,g,fun _ x => u.bypass h.flanked wheel.receives rfl g x⟩

end Charged
#print axioms Dry
#print axioms Dry.protected
#print axioms Approach.dry
#print axioms Approach.bypass
#print axioms Charged.witnesses
end GNRS.Strip
