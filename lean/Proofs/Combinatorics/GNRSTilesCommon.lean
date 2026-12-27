import Proofs.Combinatorics.GNRSTilesRing

/-!
# A common vertex type for two independently constructed surfaces

Each surface may already use subdivision vertices. Put the first
ambient type in the left summand. A vertex of the second surface
with an original label is identified with that same label on the
left. All other vertices of the second surface stay on the right.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Disc

universe u
variable {V U W J K : Type u}
  {S T : Set V} {R H R' : Set (List V)} {L M : List V} {d e n : ℕ}
  {x y : V} {G : SimpleGraph V}
  {P : J → W → W → Prop} {Q : K → W → W → Prop} {X Y : Set W} {f : V → W}

namespace Surface

namespace Common
variable {η : V → U} {θ : V → W}

/-- Only shared original labels can be identified. -/
def rename (η : V → U) (θ : V → W) (b : W) : U ⊕ W :=
  if h : b ∈ Set.range θ then .inl (η h.choose) else .inr b

theorem old (η : V → U) (inj : Function.Injective θ) (x : V) :
    rename η θ (θ x) = .inl (η x) := by
  unfold rename
  have h := Set.mem_range_self (f := θ) x
  rw [dite_eq_left h,inj h.choose_spec]

theorem injective (inj : Function.Injective η) (θ : V → W) :
    Function.Injective (rename η θ) := by
  intro a b eq
  unfold rename at eq
  split_ifs at eq with l r r
  · exact l.choose_spec.symm.trans
      ((congrArg θ (inj (Sum.inl.inj eq))).trans r.choose_spec)
  cases eq
  rfl

/-- Every overlap point has a common original label. -/
theorem collision {a : U} {b : W} (eq : Sum.inl a = rename η θ b) :
    ∃ x, η x = a ∧ θ x = b := by
  unfold rename at eq
  split at eq
  next h => exact ⟨_,(Sum.inl.inj eq).symm,h.choose_spec⟩
  cases eq

theorem intersection (A : Surface S R d) (B : Surface T H e) :
    ((Sum.inl : A.W → A.W ⊕ B.W) '' A.base) ∩ (rename A.label B.label '' B.base) =
      (Sum.inl ∘ A.label) '' (S ∩ T) := by
  ext z
  constructor
  · rintro ⟨⟨a,h,rfl⟩,⟨b,k,eq⟩⟩
    obtain ⟨x,rfl,rfl⟩ := collision eq.symm
    exact ⟨x,⟨(A.exact _).mp h,(B.exact _).mp k⟩,rfl⟩
  rintro ⟨x,⟨h,k⟩,rfl⟩
  exact ⟨⟨_,(A.exact x).mpr h,rfl⟩,⟨_,(B.exact x).mpr k,old _ B.injective x⟩⟩

#print axioms rename
#print axioms old
#print axioms injective
#print axioms collision
#print axioms intersection

end Common
end Surface
end GNRS.Depth
