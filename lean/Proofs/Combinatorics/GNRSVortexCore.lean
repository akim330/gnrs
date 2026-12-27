import Proofs.Combinatorics.GNRSVortexCorners
import Proofs.Combinatorics.GNRSVortexCotree
import Proofs.Combinatorics.GNRSVortexCutGraph
import Proofs.Combinatorics.GNRSSteinerScattering

/-!
# Finite incidence data for a connected core

The input for the combinatorial form of `sub:cut` in
`Papers/gnrs-article.tex` consists of the connected host, a base
on the ordinary vertices, perimeters with marked flags, a cellular
map of the base with poles, its Euler identity, and the old bags.
There are no length-dependent data, prescribed cut graphs or chosen
trees in this input. Pole and flag identifiers use finite ordinals
so the structure remains in the universe of the host vertices.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex
open SimpleGraph Sum

variable {V P I : Type*} {G F : SimpleGraph V} {Y T : Set V} {π : T → P}

namespace FlagMap

variable [Finite I] (D : FlagMap (auxiliary F Y T π) I)

/-- Use the slot of the marked pole-end flag at each surviving
perimeter vertex. Values off the perimeter are arbitrary. -/
def postPos (flag : T → I) (R : Set (Sym2 (Y ⊕ P))) (o : I) (Z : Set V)
    (x : ↥(Zᶜ)) : Fin (D.span R o + 1) :=
  if h : x.val ∈ T then D.slot R o (flag ⟨x.val, h⟩) else 0

lemma postPos_eq (flag : T → I) (R : Set (Sym2 (Y ⊕ P))) (o : I) (Z : Set V)
    (x : ↥(Zᶜ)) (hx : x.val ∈ T) :
    D.postPos flag R o Z x = D.slot R o (flag ⟨x.val, hx⟩) := dite_eq_left hx

end FlagMap

/-- A connected piece without apices. Here g bounds Euler genus,
p bounds the number of nonempty vortices before adding a possible
dummy pole, and w bounds the cardinality of each old bag. A core
whose base originally had no vortex receives a one-point perimeter
as in the manuscript. -/
structure Core (G : SimpleGraph V) (g p w : ℕ) where
  connected : G.Connected
  /-- Base edges of the host. Only edges inside Y are used. -/
  F : SimpleGraph V
  /-- Ordinary vertices of the base. -/
  Y : Set V
  /-- Union of all perimeter vertices. -/
  T : Set V
  /-- Number of poles. -/
  q : ℕ
  π : T → Fin q
  parts : Parts G F Y T π
  poles : q ≤ max 1 p
  /-- Number of flags of the cellular map. -/
  r : ℕ
  D : FlagMap (auxiliary F Y T π) (Fin r)
  genus : ℕ
  genus_le : genus ≤ g
  euler : Nat.card (Y ⊕ Fin q) + Nat.card (D.faces ∅) + genus =
    (auxiliary F Y T π).edgeSet.ncard + 2
  /-- At each terminal choose either flag at the pole end of its
  spoke. The old order is defined from both flags, independently
  of the choice. -/
  flag : T → Fin r
  pole : ∀ t, D.tail (flag t) = inr (π t)
  base : ∀ t, D.tail (D.a (flag t)) = inl ⟨t, parts.inside t.property⟩
  bag : T → Set V
  small : ∀ t, (bag t).ncard ≤ w
  site : ∀ t, (t : V) ∈ bag t
  occurs : ∀ x, (x ∉ Y ∨ x ∈ T) →
    ((D.old flag).induce {t | x ∈ bag t}).Connected
  extra : ∀ x y, G.Adj x y → ¬ (Steiner.internal F Y).Adj x y →
    ∃ t, x ∈ bag t ∧ y ∈ bag t

namespace Core

variable {g p w : ℕ} (C : Core G g p w)

/-- The pole and flag types really are nonempty, also for the
one-vertex host. -/
lemma terminals : C.T.Nonempty := C.parts.nonempty C.connected

lemma poles_pos : 0 < C.q := by
  obtain ⟨x, h⟩ := C.terminals
  exact (C.π ⟨x, h⟩).pos

lemma flags_pos : 0 < C.r := by
  obtain ⟨x, h⟩ := C.terminals
  exact (C.flag ⟨x, h⟩).pos

/-- After choosing lengths, the primal tree and ordered cotree can
be chosen simultaneously. All choices use only the core data. -/
theorem cut_data [Fintype V] {l : V → V → ℝ} (hl : Problem.Lengths G l) :
    ∃ (A : Forest G C.F C.Y C.T l) (B : SimpleGraph (C.Y ⊕ Fin C.q)),
      (A.poles C.π).graph ≤ B ∧ B ≤ auxiliary C.F C.Y C.T C.π ∧ B.IsTree ∧
      ∃ J : Set (Sym2 (C.Y ⊕ Fin C.q)),
        J ⊆ (auxiliary C.F C.Y C.T C.π).edgeSet \ B.edgeSet ∧ J.ncard = C.genus ∧
        ∃ L : List (Fin C.r), C.D.Joins ∅ L ∧
          C.D.selected L = (auxiliary C.F C.Y C.T C.π).edgeSet \ (B.edgeSet ∪ J) ∧
          ∀ i j, C.D.dual (C.D.selected L) i j := by
  have : Nonempty (Fin C.r) := ⟨⟨0, C.flags_pos⟩⟩
  obtain ⟨A, B, ho, hb, ht⟩ := C.parts.tree C.connected hl
  exact ⟨A, B, ho, hb, ht, C.D.cotree ht hb C.euler⟩

#print axioms FlagMap.postPos_eq
#print axioms terminals
#print axioms poles_pos
#print axioms flags_pos
#print axioms cut_data

end Core
end GNRS.Vortex
