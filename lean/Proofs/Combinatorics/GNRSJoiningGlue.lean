module

public import Proofs.Combinatorics.GNRSTilesIndexedJoin
public import Proofs.Combinatorics.GNRSTilesSlide
public import Proofs.Combinatorics.GNRSTilesRead
public import Proofs.Combinatorics.GNRSTilesRing

/-!
# Two annuli and a strip on a surface with two openings

Two disjoint annuli are absorbed at the two openings. A strip from one new
rim to the other then leaves a single opening. The family of all other
openings keeps its indices.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Depth Depth.Surface Strip Function Assignment System

universe u
variable {V : Type u} [Finite V] {P₀ P₁ H : SimpleGraph V} {S T T₂ C₀ C₁ : Set V} {q m : ℕ}
  {p : Fin q → List V} {i : Fin q} {r : Fin 2 → List V} {L Z : List V}
  {M N U O X Y : List V} {a b c d : V}

/-- Absorb one annulus at each opening. -/
theorem pair_slide (s : Surface S (Set.range r ∪ others p i) m) (o : Perimeters p)
    (win : Window S T₂ (Set.range r) (others p i))
    (R₀ : Tiles.Ring P₀ C₀ (r 0) L) (R₁ : Tiles.Ring P₁ C₁ (r 1) Z)
    (c₀ : C₀ ⊆ T₂) (c₁ : C₁ ⊆ T₂) (dis : Disjoint C₀ C₁) :
    Perimeters (revise {i} p (both L Z)) ∧
    ∃ B : Surface (S ∪ C₀ ∪ C₁) (Set.range (revise {i} p (both L Z))) m,
      ∀ x y, B.Edge x y ↔ (s.Edge x y ∨ P₀.Adj x y) ∨ P₁.Adj x y := by
  have bare : S ∩ T₂ = nodes (r 0) ∪ nodes (r 1) := by
    rw [win.meet]; ext x; simp [exposed,Fin.exists_fin_two]
  have m₀ : S ∩ C₀ = nodes (r 0) := by
    apply Set.Subset.antisymm
    · rintro x ⟨hs,hc⟩
      exact (bare.subset ⟨hs,c₀ hc⟩).resolve_right fun h =>
        Set.disjoint_left.mp dis hc (R₁.inside h)
    exact fun x h => ⟨(bare.symm.subset (.inl h)).1,R₀.inside h⟩
  have m₁ : (S ∪ C₀) ∩ C₁ = nodes (r 1) := by
    apply Set.Subset.antisymm
    · rintro x ⟨hs,hc⟩
      have hs := hs.resolve_right fun h => Set.disjoint_left.mp dis h hc
      exact (bare.subset ⟨hs,c₁ hc⟩).resolve_left fun h =>
        Set.disjoint_left.mp dis (R₀.inside h) hc
    exact fun x h => ⟨.inl (bare.symm.subset (.inr h)).1,R₁.inside h⟩
  -- Read the two openings one after the other.
  have e₀ : Set.range r ∪ others p i = insert (r 0) (insert (r 1) (others p i)) := by
    ext x; simp [Fin.exists_fin_two,eq_comm,or_assoc]
  obtain ⟨A,ea⟩ := (s.reindex e₀).slide R₀ m₀ (by
    intro x y e h
    rcases (rim_insert ..).mp e with e | e
    · refine Set.disjoint_left.mp dis h (R₁.inside ?_)
      exact e.left
    exact win.off x y e (c₀ h))
  have e₁ : insert L (insert (r 1) (others p i)) = insert (r 1) (insert L (others p i)) :=
    Set.insert_comm _ _ _
  obtain ⟨B,eb⟩ := (A.reindex e₁).slide R₁ m₁ (by
    intro x y e h
    rcases (rim_insert ..).mp e with e | e
    · refine Set.disjoint_left.mp dis (R₀.swap.inside ?_) h
      exact e.left
    exact win.off x y e (c₁ h))
  have eq : insert Z (insert L (others p i)) = Set.range (revise {i} p (both L Z)) := by
    rw [range_eq,range_two,Set.insert_comm]
    simp only [Set.insert_union,Set.singleton_union]
    rfl
  refine ⟨?_,B.reindex eq,fun x y => (eb x y).trans (or_congr (ea x y) Iff.rfl)⟩
  have sep : Separate L Z := ⟨R₀.separate.second,R₁.separate.second,R₀.separate.tall,
    R₁.separate.tall,dis.mono R₀.swap.inside R₁.swap.inside⟩
  refine o.install (Assignment.separate sep) ((o.clear (J₀ := {i}) win.off).mono_right ?_)
  rw [range_two,exposed_two]
  exact Set.union_subset (R₀.swap.inside.trans c₀) (R₁.swap.inside.trans c₁)

/-- Absorb both annuli and the strip between the new rims. -/
theorem pair_glue (s : Surface S (Set.range r ∪ others p i) m) (o : Perimeters p)
    (win : Window S T₂ (Set.range r) (others p i))
    (R₀ : Tiles.Ring P₀ C₀ (r 0) L) (R₁ : Tiles.Ring P₁ C₁ (r 1) Z)
    (c₀ : C₀ ⊆ T₂) (c₁ : C₁ ⊆ T₂) (dis : Disjoint C₀ C₁)
    (left : Same L (two a U b M)) (right : Same Z (two c O d N))
    (sub : T ⊆ T₂) (one : C₀ ∩ T = nodes (Depth.segment a U b))
    (next : C₁ ∩ T = nodes (Depth.segment c O d)) (w : Row H T a U b X c O d Y) :
    Perimeters (revise {i} p (fun _ : Fin 1 => four b M a Y.reverse d N c X.reverse)) ∧
    ∃ B : Surface (S ∪ C₀ ∪ C₁ ∪ T) (Set.range
        (revise {i} p (fun _ : Fin 1 => four b M a Y.reverse d N c X.reverse))) (m+1),
      ∀ x y, B.Edge x y ↔ ((s.Edge x y ∨ P₀.Adj x y) ∨ P₁.Adj x y) ∨ H.Adj x y := by
  obtain ⟨legs,A,ea⟩ := pair_slide s o win R₀ R₁ c₀ c₁ dis
  have bare : S ∩ T ⊆ C₀ ∪ C₁ := by
    rintro x ⟨hs,ht⟩
    obtain ⟨l,⟨j,rfl⟩,h⟩ := win.meet.subset ⟨hs,sub ht⟩
    fin_cases j
    · exact .inl (R₀.inside h)
    exact .inr (R₁.inside h)
  have meet : (S ∪ C₀ ∪ C₁) ∩ T =
      nodes (Depth.segment a U b) ∪ nodes (Depth.segment c O d) := by
    rw [← one,← next]
    ext x
    constructor
    · rintro ⟨(h | h) | h,t⟩
      · exact (bare ⟨h,t⟩).imp (⟨·,t⟩) (⟨·,t⟩)
      · exact .inl ⟨h,t⟩
      exact .inr ⟨h,t⟩
    rintro (h | h)
    · exact ⟨.inl (.inr h.1),h.2⟩
    exact ⟨.inr h.1,h.2⟩
  obtain ⟨per,B,eb⟩ := A.join_indexed o legs left right meet
    (fun x y e t => win.off x y e (sub t)) w
  exact ⟨per,B,fun x y => (eb x y).trans (or_congr (ea x y) Iff.rfl)⟩
end GNRS.Tiles
