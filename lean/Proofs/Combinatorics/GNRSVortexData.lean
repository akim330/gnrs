import Proofs.Combinatorics.GNRSSteinerContraction

/-!
# The base graph and its component terminal sets

For `lem:sphere` in §11 of `Papers/gnrs-article.tex`, retain the
entire vertex set in the base, including all vortex vertices that
become isolated. The edges outside the base must have both endpoints
in the vortex region `Z`. The connected components of this base
need separate terminal contractions, since their intrinsic distances
can differ from distances after reinstalling the vortex.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Problem Steiner

variable {V : Type*} {G F : SimpleGraph V} {Z : Set V} {l : V → V → ℝ}
  {B : ℝ} {f : V → Z}

/-- Base and vortex edges together cover the host. Edges between two
vertices of the region may be assigned to either part. -/
structure Base (G : SimpleGraph V) (Z : Set V) (F : SimpleGraph V) : Prop where
  sub : F ≤ G
  cover : ∀ x y, G.Adj x y → F.Adj x y ∨ x ∈ Z ∧ y ∈ Z

/-- The terminal set in a single component of the base. -/
abbrev terminals (Z : Set V) (C : F.ConnectedComponent) : Set C.supp :=
  {x | (x : V) ∈ Z}

/-- A component terminal has a canonical name in the whole region. -/
def name {C : F.ConnectedComponent} (z : terminals Z C) : Z :=
  ⟨z.val, z.property⟩

lemma name_injective (C : F.ConnectedComponent) (Z : Set V) :
    Function.Injective (name : terminals Z C → Z) :=
  fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : Z => z.val) he))

/-- The graph on the region uses the original distance on each
surviving edge. In the base, fibers are connected and fixed at their
terminals. The extra edges in the full graph are precisely the old
edges outside the base, with duplicates suppressed. -/
structure Reinstalled (G : SimpleGraph V) (Z : Set V) (F : SimpleGraph V)
    (l : V → V → ℝ) (B : ℝ) (f : V → Z) : Prop where
  base : Labeled F Z ∅ f
  graph : Contracts G l Z B f
  eq : quotient G f = quotient F f ⊔ (G \ F).induce Z

namespace Base

variable (D : Base G Z F)

include D

/-- Follow an ambient walk until it first reaches the region. Up to
that point each traversed edge necessarily belongs to the base. -/
lemma reaches {x z : V} (p : G.Walk x z) (hz : z ∈ Z) :
    ∃ t ∈ Z, F.Reachable x t := by
  induction p with
  | nil => exact ⟨_, hz, .rfl⟩
  | @cons x y z e p ih =>
    rcases D.cover _ _ e with he | h
    · obtain ⟨t, ht, hr⟩ := ih hz
      exact ⟨t, ht, he.reachable.trans hr⟩
    · exact ⟨x, h.1, .rfl⟩

/-- Every component, including an isolated vortex vertex, has at
least one terminal. -/
theorem meets (gc : G.Connected) (hz : Z.Nonempty) (C : F.ConnectedComponent) :
    (terminals Z C).Nonempty := by
  obtain ⟨x, hx⟩ := C.nonempty_supp
  obtain ⟨z, hz⟩ := hz
  obtain ⟨p⟩ := gc x z
  obtain ⟨t, ht, hr⟩ := D.reaches p hz
  exact ⟨⟨t, (ConnectedComponent.sound hr.symm).trans hx⟩, ht⟩

/-- Inherited weights on each base component remain positive and
symmetric. -/
lemma lengths (hl : Lengths G l) (C : F.ConnectedComponent) :
    Lengths (F.induce C.supp) (fun x y : C.supp => l x y) :=
  ⟨fun _ _ e => hl.pos _ _ (D.sub e), fun _ _ e => hl.symm _ _ (D.sub e)⟩

/-- The same labels witness connected fibers after the host's extra
edges have been reinstalled. -/
lemma labeled (H : Labeled F Z ∅ f) : Labeled G Z ∅ f := by
  refine ⟨H.fixed, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := H.path x hx
  refine ⟨p.mapLe D.sub, ?_⟩
  intro v hv
  rw [Walk.support_mapLe_eq_support] at hv
  exact hp v hv

/-- Equality of the unweighted graphs, including all possible
coincidences between a quotient edge and an old vortex edge. -/
theorem reinstall_eq (H : Labeled F Z ∅ f) :
    quotient G f = quotient F f ⊔ (G \ F).induce Z := by
  ext a b
  rw [sup_adj, induce_adj, sdiff_adj]
  constructor
  · rintro ⟨hne, x, y, hx, hy, e⟩
    by_cases h : F.Adj x y
    · exact Or.inl ⟨hne, x, y, hx, hy, h⟩
    obtain ⟨h₁, h₂⟩ := (D.cover _ _ e).resolve_left h
    have ha : (⟨x, h₁⟩ : Z) = a := (H.fixed ⟨x, h₁⟩).2.symm.trans hx
    have hb : (⟨y, h₂⟩ : Z) = b := (H.fixed ⟨y, h₂⟩).2.symm.trans hy
    rw [← ha, ← hb]
    exact Or.inr ⟨e, h⟩
  · rintro (⟨hne, x, y, hx, hy, e⟩ | ⟨e, _⟩)
    · exact ⟨hne, x, y, hx, hy, D.sub e⟩
    · exact ⟨fun h => e.ne (congrArg Subtype.val h), a, b,
        (H.fixed a).2, (H.fixed b).2, e⟩

end Base

#print axioms name_injective
#print axioms Base.reaches
#print axioms Base.meets
#print axioms Base.lengths
#print axioms Base.labeled
#print axioms Base.reinstall_eq

end GNRS.Vortex
