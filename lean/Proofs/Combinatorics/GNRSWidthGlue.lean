import Proofs.Combinatorics.GNRSWidthPassage

/-!
# Independent gluing along a common face

The two child producers see the same incoming list and slots.
Their exposed traces agree before any trials are drawn. We retain
every assertion on each side and upgrade one-column estimates to
two-column estimates across the join.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}
variable {T : Room H} {Z : Deck C T} {S : Station dist H R A B π k m M β}
variable [Fintype V] {K : Type} {i j : K} {x y : V} {z : Option V} {s : ℝ}

namespace Plot
variable {P Q W : Plot K C T}


variable (overlap : P.region ∩ Q.region ⊆ P.face ∩ Q.face)
include overlap

theorem meet (Z : Deck C T) (f : K → C.Index) : (P.play Z f).Meets (Q.play Z f) := by
  constructor
  · rw [(P.ok Z f).region, (Q.ok Z f).region, (P.ok Z f).face, (Q.ok Z f).face]
    exact overlap
  · intro i
    rw [(P.ok Z f).ref, (Q.ok Z f).ref]
    exact Law.AgreeOn.refl _ _

/-- Glue the second region onto the first. -/
def glue (overlap : P.region ∩ Q.region ⊆ P.face ∩ Q.face) : Plot K C T where
  region := P.region ∪ Q.region
  face := P.face
  play Z f := Stage.append (meet overlap Z f)
  ok Z f := by
    refine ⟨?_, (P.ok Z f).face, (P.ok Z f).ref⟩
    exact congrArg₂ (· ∪ ·) (P.ok Z f).region (Q.ok Z f).region

theorem glue_left : P.Embeds (glue overlap) := by
  refine ⟨⟨Set.subset_union_left, fun _ _ h Z f => .inl (h Z f), ?_⟩, ?_⟩
  · rintro x z s ⟨present,h⟩
    refine ⟨present.mono Set.subset_union_left, fun Z f => ?_⟩
    apply (h Z f).left (meet overlap Z f).ready
    change Present (P.play Z f).region x z
    rwa [(P.ok Z f).region]
  intro i
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x h Z f
    refine ⟨.inl (h Z f).1, (meet overlap Z f).ready.center_left ?_ (h Z f).2⟩
    exact (P.play Z f).outer _ (h Z f).1
  · rintro B x z ⟨present,h⟩
    refine ⟨present.mono Set.subset_union_left, fun Z f d size clear => ?_⟩
    apply (h Z f d size clear).left (meet overlap Z f).ready
    change Present (P.play Z f).region x z
    rwa [(P.ok Z f).region]
  · intro x h Z f
    refine ⟨.inl (h Z f).1, ?_⟩
    rintro ⟨u,v⟩
    have mem := (P.play Z f).outer _ (h Z f).1
    exact (((meet overlap Z f).ready.left u v (f i)).oneMass mem).trans ((h Z f).2 u)

theorem cross_left (hy : y ∈ Q.region) : P.Cross (glue overlap) y := by
  have convert (x : V) (hx : x ∈ P.region) (Z : Deck C T) (f : K → C.Index)
      (d : ℝ) (h : Estimate (P.play Z f).trial x none d) :
      Estimate ((glue overlap).play Z f).trial x (some y) d := by
    apply (meet overlap Z f).ready.across_left _ _ h
    · change x ∈ (P.play Z f).region
      rwa [(P.ok Z f).region]
    · change y ∈ (Q.play Z f).region
      rwa [(Q.ok Z f).region]
  have present (x : V) (hx : x ∈ P.region) : Present (glue overlap).region x (some y) :=
    ⟨.inl hx, fun _ e => .inr (Option.some.inj e ▸ hy)⟩
  exact ⟨fun x _ h => ⟨present x h.1.1, fun Z f => convert x h.1.1 Z f _ (h.2 Z f)⟩,
    fun _ _ x h => ⟨present x h.1.1, fun Z f d small clear =>
      convert x h.1.1 Z f _ (h.2 Z f d small clear)⟩⟩

theorem glue_right : Q.Embeds (glue overlap) := by
  refine ⟨⟨Set.subset_union_right, fun _ _ h Z f => .inr (h Z f), ?_⟩, ?_⟩
  · rintro x z s ⟨present,h⟩
    refine ⟨present.mono Set.subset_union_right, fun Z f => ?_⟩
    apply (h Z f).right (meet overlap Z f).ready
    change Present (Q.play Z f).region x z
    rwa [(Q.ok Z f).region]
  intro i
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x h Z f
    refine ⟨.inr (h Z f).1, (meet overlap Z f).ready.center_right ?_ (h Z f).2⟩
    exact (Q.play Z f).outer _ (h Z f).1
  · rintro B x z ⟨present,h⟩
    refine ⟨present.mono Set.subset_union_right, fun Z f d size clear => ?_⟩
    apply (h Z f d size clear).right (meet overlap Z f).ready
    change Present (Q.play Z f).region x z
    rwa [(Q.ok Z f).region]
  · intro x h Z f
    refine ⟨.inr (h Z f).1, ?_⟩
    rintro ⟨u,v⟩
    have mem := (Q.play Z f).outer _ (h Z f).1
    exact (((meet overlap Z f).ready.right u v (f i)).oneMass mem).trans ((h Z f).2 v)

theorem cross_right (hy : y ∈ P.region) : Q.Cross (glue overlap) y := by
  have convert (x : V) (hx : x ∈ Q.region) (Z : Deck C T) (f : K → C.Index)
      (d : ℝ) (h : Estimate (Q.play Z f).trial x none d) :
      Estimate ((glue overlap).play Z f).trial x (some y) d := by
    apply (meet overlap Z f).ready.across_right _ _ h
    · change x ∈ (Q.play Z f).region
      rwa [(Q.ok Z f).region]
    · change y ∈ (P.play Z f).region
      rwa [(P.ok Z f).region]
  have present (x : V) (hx : x ∈ Q.region) : Present (glue overlap).region x (some y) :=
    ⟨.inr hx, fun _ e => .inl (Option.some.inj e ▸ hy)⟩
  exact ⟨fun x _ h => ⟨present x h.1.1, fun Z f => convert x h.1.1 Z f _ (h.2 Z f)⟩,
    fun _ _ x h => ⟨present x h.1.1, fun Z f d small clear =>
      convert x h.1.1 Z f _ (h.2 Z f d small clear)⟩⟩

#print axioms meet
#print axioms glue
#print axioms glue_left
#print axioms glue_right
#print axioms cross_left
#print axioms cross_right

end Plot
end GNRS.Width
