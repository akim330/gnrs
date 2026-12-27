import Proofs.Combinatorics.GNRSStripAcross

/-!
# A divider has no vertex anywhere inside the two protected cuts

Each removed vertex is on a restoration path, so belongs to the
common society. Since both rims were protected, the whole cut
lies outside both closed cores and avoids the old exceptional set.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
    {Z K R J S D X Y : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y : V}


namespace Halo
variable {l : Halo G Z K R D₀ L} {j : Halo G Z J S D₁ L'}

omit [Fintype V] in
lemma _root_.GNRS.Strip.Divider.seen {A B U W X : Set V}
    (h : Divider H A B U W D k) (sub : U ⊆ X) (step : ∀ ⦃x y⦄, H.Adj x y → y ∈ X) :
    D ⊆ X := by
  intro z hz
  obtain ⟨x,m,y,_,P,p,e⟩ := h.test.path hz
  exact propagate (P := fun t => t ∈ X) p.conn p.start (sub m) (fun _ _ _ _ a _ => step a)
    (e.superset (Set.mem_singleton z)).1

lemma Local.far (b : l.Local H) (div : Divider H (nodes L) (nodes L') X Y D k)
    (sub : X ⊆ nodes L) : Disjoint D (l.core ∪ Z) := by
  have seen : D ⊆ l.society \ Z := div.seen
    (fun _ m => ⟨l.in_society (sub m),Set.disjoint_left.mp l.flat.clean (l.rim (sub m)).1⟩)
    (fun _ _ e => ⟨l.before (b.sub e.symm),(b.sub e).2.2⟩)
  apply Set.disjoint_left.mpr
  intro z m bad
  have on := seen m
  have core := bad.resolve_right on.2
  exact Set.disjoint_right.mp div.clear m (.inl
    ((l.society_iff.mp on.1).resolve_left (not_not.mpr core)))

omit [Fintype V] in
lemma _root_.GNRS.Strip.Divider.symm {A B U W : Set V}
    (h : Divider H A B U W D k) : Divider H B A W U D k :=
  ⟨h.small,h.test.symm,Set.union_comm _ _ ▸ h.clear,h.full.symm⟩

lemma far_both (left : l.Local H) (right : j.Local H)
    (div : Divider H (nodes L) (nodes L') X Y D k)
    (sub : X ⊆ nodes L) (sub' : Y ⊆ nodes L') :
    Disjoint D (l.core ∪ j.core ∪ Z) := by
  obtain ⟨a,c⟩ := Set.disjoint_union_right.mp (left.far div sub)
  have b := (right.far div.symm sub').mono_right Set.subset_union_left
  exact Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨a,b⟩,c⟩

#print axioms Divider.seen
#print axioms Local.far
#print axioms Divider.symm
#print axioms far_both
end Halo
end GNRS.Flat
