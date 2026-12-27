import Proofs.Combinatorics.GNRSTilesCommon

/-!
# Presenting a surface in a fixed ambient type

Both meshes will use the same map f for the original vertices.
Subdivision vertices occur separately. The fields record the
membership and boundary tests needed after identifying the seam.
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

/-- A mesh presented at prescribed original labels. -/
structure View (f : V → W) (S : Set V) (R : Set (List V)) (d : ℕ)
    (X : Set W) (P : J → W → W → Prop) : Prop where
  mesh : Mesh X P d
  members : ∀ x, f x ∈ X ↔ x ∈ S
  border : ∀ a b, Exposed P a b ↔ ∃ x y, f x = a ∧ f y = b ∧ Rim R x y

theorem present (A : Surface S R d) (η : A.W → W) (inj : Function.Injective η)
    (same : ∀ x, η (A.label x) = f x) :
    View f S R d (η '' A.base) (Promote η A.sides) ∧
      ∀ x y, Side (Promote η A.sides) (f x) (f y) ↔ A.Edge x y := by
  refine ⟨⟨Promote.mesh inj A.mesh,?_,?_⟩,?_⟩
  · intro x
    rw [← same,← A.exact]
    exact ⟨fun ⟨_,h,e⟩ => inj e ▸ h,fun h => ⟨_,h,rfl⟩⟩
  · intro a b
    rw [Promote.border inj]
    constructor
    · rintro ⟨p,q,h,rfl,rfl⟩
      obtain ⟨x,y,rfl,rfl,g⟩ := (A.border _ _).mp h
      exact ⟨x,y,(same x).symm,(same y).symm,g⟩
    rintro ⟨x,y,rfl,rfl,g⟩
    exact ⟨_,_,A.open_iff.mpr g,same x,same y⟩
  intro x y
  rw [← same,← same,Promote.at_side inj]
  rfl

/-- Common boundary darts, in both directions. -/
def sharedRims (R H : Set (List V)) := {p : V × V | Rim R p.1 p.2 ∧ Rim H p.1 p.2}

namespace View
variable (A : View f S R d X P) (B : View f T H e Y Q) (inj : Function.Injective f)
include A inj

theorem listed : Exposed P (f x) (f y) ↔ Rim R x y := by
  rw [A.border]
  refine ⟨?_,fun h => ⟨x,y,rfl,rfl,h⟩⟩
  rintro ⟨u,v,s,t,h⟩
  exact inj s ▸ inj t ▸ h

include B

theorem shared : overlap P Q = Prod.map f f '' sharedRims R H := by
  ext ⟨a,b⟩
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨x,y,rfl,rfl,h⟩ := (A.border a b).mp p
    exact ⟨(x,y),⟨h,(B.listed inj).mp q⟩,rfl⟩
  rintro ⟨⟨x,y⟩,⟨h,k⟩,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨(A.listed inj).mpr h,(B.listed inj).mpr k⟩

theorem seam (both : X ∩ Y = f '' (S ∩ T)) (live : (S ∩ T).Nonempty)
    (meets : ∀ x ∈ S ∩ T, ∃ y, Rim R x y ∧ Rim H x y) :
    Seam X Y P Q := by
  refine ⟨by rw [both]; exact live.image _,?_⟩
  intro a h k
  obtain ⟨x,m,rfl⟩ := both.subset ⟨h,k⟩
  obtain ⟨y,u,v⟩ := meets x m
  exact ⟨f y,(A.listed inj).mpr u,(B.listed inj).mpr v⟩

#print axioms View
#print axioms present
#print axioms sharedRims
#print axioms listed
#print axioms shared
#print axioms seam

end View
end Surface
end GNRS.Depth
