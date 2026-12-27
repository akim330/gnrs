import Proofs.Combinatorics.GNRSDepthLids

/-!
# Closing all openings of a polygonal mesh

The closed mesh has Euler parameter g and every ordered spoke
pair in a common triangle. The index q may be zero.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Relation Disc
variable {J K W : Type u} {P : J → V → V → Prop} {Q : K → V → V → Prop}
  {S T : Set V} {d e n : ℕ} {x y z t u v : V} {i j k : J}

variable {g q : ℕ} {L : Fin q → List V} {b : Fin q → V}
  {A : Set (Fin q)} {r s : Fin q}

theorem Perimeters.map (H : Perimeters L) {η : V → W} (inj : Function.Injective η) :
    Perimeters (fun i => (L i).map η) := by
  refine ⟨fun i => (H.nd i).map inj,fun i => by simpa using H.long i,?_⟩
  intro i j x xi xj
  obtain ⟨u,a,rfl⟩ := List.mem_map.mp xi
  obtain ⟨v,f,e⟩ := List.mem_map.mp xj
  exact H.unique a (inj e ▸ f)

theorem Border.map {B : List V} (h : Border B x y) (η : V → W) :
    Border (B.map η) (η x) (η y) :=
  h.imp (fun e => e.map _) (fun e => e.map _)

theorem Border.mapped {B : List V} {η : V → W} {a c : W} :
    Border (B.map η) a c ↔ ∃ x y, Border B x y ∧ η x = a ∧ η y = c := by
  constructor
  · rintro (h|h)
    · obtain ⟨x,y,m,rfl,rfl⟩ := Next.of_map h
      exact ⟨x,y,.inl m,rfl,rfl⟩
    obtain ⟨x,y,m,rfl,rfl⟩ := Next.of_map h
    exact ⟨y,x,.inr m,rfl,rfl⟩
  rintro ⟨x,y,m,rfl,rfl⟩
  exact m.map η

variable [Finite V]

theorem Lids.all (M : Mesh S P (g+q)) (rim : ∀ x y, Exposed P x y ↔ ∃ i, Border (L i) x y)
    (legs : Perimeters L) (inj : Function.Injective b) (off : ∀ i, b i ∉ S) (U : Set (Fin q)) :
    ∃ (K : Type u) (Q : K → V → V → Prop), Lids S P g L b U Q := by
  induction U, Set.toFinite U using Set.Finite.induction_on with
  | empty => exact ⟨_,_,Lids.start M rim⟩
  | @insert i U free _ ih =>
    obtain ⟨_,_,H⟩ := ih
    exact ⟨_,_,H.add legs inj off free⟩

theorem Mesh.close_all (M : Mesh S P (g+q))
    (rim : ∀ x y, Exposed P x y ↔ ∃ i, Border (L i) x y)
    (legs : Perimeters L) (inj : Function.Injective b) (off : ∀ i, b i ∉ S) :
    ∃ (K : Type u) (Q : K → V → V → Prop),
      Mesh (S ∪ Set.range b) Q g ∧ (∀ x y, ¬Exposed Q x y) ∧
      (∀ x y, Side Q x y ↔ Side P x y ∨ ∃ i, Spoke (b i) (L i) x y) ∧
      ∀ i x y, Next (L i) x y → Angle Q (b i) x y := by
  obtain ⟨K,Q,H⟩ := Lids.all M rim legs inj off Set.univ
  refine ⟨K,Q,?_,?_,?_,fun i => H.angle i (Set.mem_univ _)⟩
  · simpa [Set.ncard_univ] using H.mesh
  · intro x y
    simp [H.border]
  simpa using H.sides

#print axioms Perimeters.map
#print axioms Border.map
#print axioms Border.mapped
#print axioms Lids.all
#print axioms Mesh.close_all

end GNRS.Depth
