import Proofs.Combinatorics.GNRSChannelRingRetain
import Proofs.Combinatorics.GNRSChannelRingTraversal

/-!
# Sector lengths and a traversal of an additional sector

A single reserved interior column witnesses positive length of
the lower side. The upper side contains the two spare gates even
when the radial interiors are empty.
-/

namespace GNRS.Flat.Channel.Fan.Layout
open SimpleGraph Set Disc List Tiles Round Depth.Strip

variable {V : Type*} {G : SimpleGraph V} {n D a b d l width : ℕ}
  {U : Channel G n D} {o i g h k t j : Fin n} {x y : ℕ → Fin n}
  {A B O I P Q : List V} {S : Set V}

theorem lower_length (f : Layout U o a d x y i g h k t j)
    (outer : (U.wheel a).rim ~r two (U.start a i) A (U.start a j) B)
    (s : U.SpanAt a A g h k t) (room : offset o h + 1 < offset o k) :
    0 < s.lower.length := by
  let u := spin o (offset o h+1)
  have val : offset o u = offset o h+1 :=
    spin_inj o (offset_lt _ _) (by have := offset_lt o k; omega) (spin_offset _ _)
  have m := (U.wheel a).between_inner o (by omega : offset o h < offset o u)
    (by omega : offset o u < offset o k) (f.site h) (f.site k) (s.base outer) (f.site u)
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem (mem_nodes.mp m))

theorem upper_length (s : U.SpanAt a A g h k t) :
    0 < (U.sectorTop a b i j O P Q s).length := by simp [sectorTop,Span.upper]

variable [Fintype V] {D₀ : Column.Rotation G}
  {C : Sheet D₀ S (U.wheel a).rim} {H : Sheet D₀ S (U.wheel b).rim}

theorem traversal (f : Layout U o a d x y i g h k t j)
    (r : C.Cuts H (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B O I P Q)
    (s : U.SpanAt a A g h k t)
    (cut : C.Split H r.sheet r.flip.sheet)
    (fit : U.band a (b-a) ⊆ C.zone H)
    (ab : a+d < b) (bd : b ≤ D)
    (west : nodes (Depth.segment (U.start a i) P (U.stop (b-1) i)) ⊆ U.privatePath a b i)
    (east : nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j)) ⊆ U.privatePath a b j)
    (two : Biconnected G S) :
    ∃ M : Traversal r.sheet.graph r.sheet.face
      (U.stop (a-1) h) s.lower (U.stop (a-1) k) s.right (U.stop (a-1) t)
      (U.sectorTop a b i j O P Q s) (U.stop (a-1) g) s.left d
      (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y),
      ∀ v ≤ d, U.Arch o a v (x v) (y v) (M.rails.path v) := by
  obtain ⟨F,e,R,h,u⟩ := f.rails r s cut fit ab bd west east two
  exact ⟨⟨⟨F,e⟩,R,u⟩,h⟩

#print axioms lower_length
#print axioms upper_length
#print axioms traversal
end GNRS.Flat.Channel.Fan.Layout
