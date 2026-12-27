import Proofs.Combinatorics.GNRSChannelRingSpan
import Proofs.Combinatorics.GNRSChannelRingBoundaries

/-!
# Assigning the marked sites to the four sides of a sector

There is a spare column beyond each marked seam. Strict order
on the old rim is the only requirement. In particular the selected
columns need not be consecutive and their spacings may differ.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List Depth.Strip

variable {V : Type*} {G : SimpleGraph V} {n D a b d r : ℕ}
  {U : Channel G n D} {o i g h k t j u : Fin n} {x y : ℕ → Fin n}
  {A B O I P Q : List V} {S : Set V}

/-- Starting and ending at the old pins, with the two inner
corners delimiting the lower horizontal side. -/
abbrev SpanAt (U : Channel G n D) (a : ℕ) (A : List V) (g h k t : Fin n) :=
  Span A (U.stop (a-1) g) (U.stop (a-1) h) (U.stop (a-1) k) (U.stop (a-1) t)

/-- The rim as given directly by the two radial cuts. -/
abbrev sectorRim (U : Channel G n D) (a b : ℕ) (i j : Fin n) (A O P Q : List V) :=
  four (U.start a i) A (U.start a j) Q (U.stop (b-1) j) O.reverse (U.stop (b-1) i) P.reverse

/-- The upper side from the outer right to the outer left pin. -/
abbrev sectorTop (U : Channel G n D) (a b : ℕ) (i j : Fin n) (O P Q : List V)
    (s : U.SpanAt a A g h k t) :=
  s.upper (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) P.reverse Q O.reverse

namespace Fan

/-- The left seam contains every x index, the right every y
index. The spare columns are i and j. -/
structure Layout (U : Channel G n D) (o : Fin n) (a d : ℕ) (x y : ℕ → Fin n)
    (i g h k t j : Fin n) : Prop where
  fan : U.Fan o a d x y
  ig : offset o i < offset o g
  gx : offset o g < offset o (x d)
  xh : offset o (x 0) < offset o h
  hk : offset o h < offset o k
  ky : offset o k < offset o (y 0)
  yt : offset o (y d) < offset o t
  tj : offset o t < offset o j

namespace Layout

variable (f : Layout U o a d x y i g h k t j)
  (outer : (U.wheel a).rim ~r two (U.start a i) A (U.start a j) B)
  (s : U.SpanAt a A g h k t)

include f

theorem order (rd : r ≤ d) :
    offset o g < offset o (x r) ∧ offset o (x r) < offset o h ∧
    offset o k < offset o (y r) ∧ offset o (y r) < offset o t := by
  obtain ⟨v,w⟩ := f.fan.incl rd le_rfl
  obtain ⟨p,q⟩ := f.fan.incl (Nat.zero_le _) rd
  exact ⟨f.gx.trans_le v,p.trans_lt f.xh,f.ky.trans_le q,w.trans_lt f.yt⟩

theorem gh : offset o g < offset o h :=
  (f.order le_rfl).1.trans (f.order le_rfl).2.1

theorem kt : offset o k < offset o t :=
  (f.order le_rfl).2.2.1.trans (f.order le_rfl).2.2.2

theorem ij : offset o i < offset o j :=
  f.ig.trans (f.gh.trans (f.hk.trans (f.kt.trans f.tj)))

theorem left : offset o i < offset o (x d) := f.ig.trans f.gx
theorem right : offset o (y d) < offset o j := f.yt.trans f.tj

theorem site (u : Fin n) : U.stop (a-1) u ∈ (U.wheel a).block u :=
  U.stop_block f.fan.pos (by have := f.fan.room; omega) u

include outer

theorem choose_span (ad : a < D) : Nonempty (U.SpanAt a A g h k t) :=
  (U.wheel a).span o f.ig f.gh f.hk f.kt f.tj (U.first _ ad i) (f.site g) (f.site h)
    (f.site k) (f.site t) (U.first _ ad j) outer

theorem first (rd : r ≤ d) :
    U.stop (a-1) (x r) ∈ Depth.segment (U.stop (a-1) g) s.left (U.stop (a-1) h) := by
  have m := (U.wheel a).between_inner o (f.order rd).1 (f.order rd).2.1
    (f.site g) (f.site h) (s.west outer) (f.site (x r))
  exact List.mem_cons_of_mem _ (List.mem_append_left _ m)

theorem last (rd : r ≤ d) :
    U.stop (a-1) (y r) ∈ Depth.segment (U.stop (a-1) k) s.right (U.stop (a-1) t) := by
  have m := (U.wheel a).between_inner o (f.order rd).2.2.1 (f.order rd).2.2.2
    (f.site k) (f.site t) (s.east outer) (f.site (y r))
  exact List.mem_cons_of_mem _ (List.mem_append_left _ m)

theorem low :
    nodes (Depth.segment (U.stop (a-1) h) s.lower (U.stop (a-1) k)) ⊆
      U.sector o a 0 (x 0) (y 0) := by
  intro z m
  obtain ⟨v,l,r,u⟩ := (U.wheel a).between_outer o f.hk (f.site h) (f.site k)
    (s.base outer) m
  exact ⟨0,le_rfl,v,f.xh.le.trans l,r.trans f.ky.le,U.core _ _ _ u⟩

theorem contact (lo : offset o h < offset o u) (hi : offset o u < offset o k) :
    U.stop (a-1) u ∈ Depth.segment (U.stop (a-1) h) s.lower (U.stop (a-1) k) := by
  have m := (U.wheel a).between_inner o lo hi (f.site h) (f.site k) (s.base outer) (f.site u)
  exact List.mem_cons_of_mem _ (List.mem_append_left _ m)

theorem seams (ab : a < b) (keep : ∀ v, offset o i < offset o v → offset o v < offset o j →
      U.privatePath a b v ⊆ S) :
    nodes (Depth.segment (U.stop (a-1) g) s.left (U.stop (a-1) h)) ∪
    nodes (Depth.segment (U.stop (a-1) k) s.right (U.stop (a-1) t)) ⊆
      S ∩ nodes (U.wheel a).rim := by
  rintro z (m|m)
  · obtain ⟨v,l,r,u⟩ := (U.wheel a).between_outer o f.gh (f.site g) (f.site h)
      (s.west outer) m
    exact ⟨keep v (f.ig.trans_le l) (r.trans_lt (f.hk.trans (f.kt.trans f.tj)))
      (.inr ⟨a,le_rfl,ab,.inl u⟩),(U.wheel a).sub v u⟩
  obtain ⟨v,l,r,u⟩ := (U.wheel a).between_outer o f.kt (f.site k) (f.site t)
    (s.east outer) m
  exact ⟨keep v ((f.ig.trans (f.gh.trans f.hk)).trans_le l) (r.trans_lt f.tj)
    (.inr ⟨a,le_rfl,ab,.inl u⟩),(U.wheel a).sub v u⟩

#print axioms order
#print axioms gh
#print axioms kt
#print axioms ij
#print axioms left
#print axioms right
#print axioms site
#print axioms choose_span
#print axioms first
#print axioms last
#print axioms low
#print axioms contact
#print axioms seams

end Layout
end Fan
end GNRS.Flat.Channel
