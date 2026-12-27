import Proofs.Combinatorics.GNRSTilesView

/-!
# Joining two independently drawn surfaces

An apparent duplicate side in the two drawings need not belong
to the common boundary. Resolve such sides by subdivision, then
glue just the exposed darts. The resulting graph on ordinary
labels is exactly the union, with both implications recorded.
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

/-- Incidence and Euler tests in terms of original vertices. -/
structure JoinData (S T : Set V) (R H R' : Set (List V)) (d e n : ℕ) : Prop where
  live : (S ∩ T).Nonempty
  meets : ∀ x ∈ S ∩ T, ∃ y, Rim R x y ∧ Rim H x y
  update : ∀ x y, Rim R' x y ↔ (Rim R x y ∧ ¬Rim H x y) ∨ (Rim H x y ∧ ¬Rim R x y)
  count : 2*n + 4 + (sharedRims R H).ncard = 2*d + 2*e + 2*(S ∩ T).ncard

theorem View.merge [Finite W] (A : View f S R d X P) (B : View f T H e Y Q)
    (inj : Function.Injective f) (both : X ∩ Y = f '' (S ∩ T))
    (h : JoinData S T R H R' d e n) :
    ∃ C : Surface (S ∪ T) R' n,
      ∀ x y, C.Edge x y ↔ Side P (f x) (f y) ∨ Side Q (f x) (f y) := by
  obtain ⟨U,U',P',Q',r⟩ := Resolved.resolve A.mesh B.mesh
  have join := A.seam B inj both h.live h.meets
  have lifted : Mesh (U ∪ U') (glue P' Q') n := by
    apply r.attach join
    rw [A.shared B inj,both,Set.ncard_image_of_injective _ (inj.prodMap inj),
      Set.ncard_image_of_injective _ inj]
    exact h.count
  let η : V → Reserve W := fun x => Depth.original (f x)
  have members (x : V) : η x ∈ U ∪ U' ↔ x ∈ S ∪ T := by
    unfold η
    rw [Set.mem_union,r.left.members,r.right.members,A.members,B.members]
    rfl

  have boundary (a b : Reserve W) :
      Exposed (glue P' Q') a b ↔ ∃ x y, η x = a ∧ η y = b ∧ Rim R' x y := by
    rw [r.open_eq join]
    constructor
    · rintro ⟨u,v,rfl,rfl,k⟩
      have old : ∃ x y, f x = u ∧ f y = v := by
        rcases k with ⟨p,_⟩|⟨q,_⟩
        · obtain ⟨x,y,a,b,_⟩ := (A.border u v).mp p
          exact ⟨x,y,a,b⟩
        obtain ⟨x,y,a,b,_⟩ := (B.border u v).mp q
        exact ⟨x,y,a,b⟩
      obtain ⟨x,y,rfl,rfl⟩ := old
      refine ⟨x,y,rfl,rfl,(h.update x y).mpr ?_⟩
      rwa [A.listed inj,B.listed inj] at k
    rintro ⟨x,y,rfl,rfl,e⟩
    refine ⟨f x,f y,rfl,rfl,?_⟩
    rw [A.listed inj,B.listed inj]
    exact (h.update x y).mp e
  refine ⟨⟨_,inferInstance,_,η,original_inj.comp inj,_,_,lifted,members,boundary⟩,?_⟩
  exact fun _ _ => r.kept A.mesh B.mesh

/-- Merge independent presentations without changing the induced ordinary graph. -/
theorem merge (A : Surface S R d) (B : Surface T H e)
    (h : JoinData S T R H R' d e n) :
    ∃ C : Surface (S ∪ T) R' n, ∀ x y, C.Edge x y ↔ A.Edge x y ∨ B.Edge x y := by
  let _ := A.finite
  let _ := B.finite
  let f : V → A.W ⊕ B.W := Sum.inl ∘ A.label
  have inj : Function.Injective f := Sum.inl_injective.comp A.injective
  obtain ⟨left,a⟩ := A.present (f := f) Sum.inl Sum.inl_injective (fun _ => rfl)
  obtain ⟨right,b⟩ := B.present (f := f) (Common.rename A.label B.label)
    (Common.injective A.injective _) (Common.old _ B.injective)
  obtain ⟨C,edges⟩ := left.merge right inj (Common.intersection A B) h
  exact ⟨C,fun x y => (edges x y).trans (or_congr (a x y) (b x y))⟩

#print axioms JoinData
#print axioms View.merge
#print axioms merge

end Surface
end GNRS.Depth
