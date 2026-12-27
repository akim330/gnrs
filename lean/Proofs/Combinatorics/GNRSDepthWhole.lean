import Proofs.Combinatorics.GNRSDepthCloseAll

/-!
# Reading a closed mesh on the active vertex labels

The ambient type can contain isolated unused labels. All edges
and all angle witnesses occur on the range of the injection.
Connectivity and Euler counting therefore pass to the actual
graph on the active vertices alone.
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

variable {G : SimpleGraph V} {η : V → W} {F : J → W → W → Prop}

/-- A closed mesh with all polygon sides exactly the graph edges. -/
structure Whole (G : SimpleGraph V) (η : V → W) (F : J → W → W → Prop) (d : ℕ) : Prop where
  mesh : Mesh (Set.range η) F d
  inj : Function.Injective η
  closed : ∀ a b, ¬Exposed F a b
  sides : ∀ x y, Side F (η x) (η y) ↔ G.Adj x y

namespace Whole
variable (H : Whole G η F d)
include H

theorem across {R : W → W → Prop}
    (supported : ∀ a b, R a b → a ∈ Set.range η ∧ b ∈ Set.range η)
    (p : EqvGen R (η x) (η y)) : EqvGen (fun u v => R (η u) (η v)) x y := by
  refine lift_chain (fun a v => η v = a) ?_ ?_ p rfl rfl
  · rintro _ u v rfl e
    rw [H.inj e]
    exact .refl _
  intro a b h
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := supported a b h
  exact ⟨u,v,rfl,rfl,.rel _ _ h⟩

theorem turn (h : F i (η x) (η y)) : ∃! z, F i (η x) (η z) ∧ z ≠ y := by
  obtain ⟨a,⟨m,ne⟩,unique⟩ := H.mesh.turn h
  obtain ⟨z,rfl⟩ := H.mesh.last ⟨_,m⟩
  exact ⟨z,⟨m,fun e => ne (congrArg η e)⟩,fun v k => H.inj (unique _ ⟨k.1,H.inj.ne k.2⟩)⟩

theorem polygon (h : F i (η x) (η y)) (k : F i (η z) (η t)) :
    EqvGen (fun u v => F i (η u) (η v)) x z :=
  H.across (fun _ _ e => ⟨H.mesh.inside e,H.mesh.inside (H.mesh.symm e)⟩) (H.mesh.polygon h k)

theorem link (h : G.Adj x y) (k : G.Adj x z) :
    EqvGen (fun u v => Angle F (η x) (η u) (η v)) y z := by
  apply H.across _ (H.mesh.link ((H.sides _ _).mpr h) ((H.sides _ _).mpr k))
  rintro a b ⟨i,f,g⟩
  exact ⟨H.mesh.last ⟨i,f⟩,H.mesh.last ⟨i,g⟩⟩

theorem connected : G.Connected := by
  obtain ⟨_,x,rfl⟩ := H.mesh.inhabited
  refine (connected_iff_exists_forall_reachable _).mpr ⟨x,?_⟩
  intro y
  have path : EqvGen G.Adj x y := EqvGen.mono
    (fun u v => (H.sides u v).mp) _ _
    (H.across (fun _ _ h => ⟨H.mesh.first h,H.mesh.last h⟩)
      (H.mesh.connected (Set.mem_range_self x) (Set.mem_range_self y)))
  induction path with
  | rel _ _ e => exact e.reachable
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- The face labels and corner witnesses do not change in passing
to the graph on the active vertices. -/
def tiles : Tiles G J where
  side i x y := F i (η x) (η y)
  symm _ _ _ h := H.mesh.symm h
  edge i _ _ h := (H.sides _ _).mp ⟨i,h⟩
  cover _ _ := (H.sides _ _).mpr
  used i := by
    obtain ⟨a,b,m⟩ := H.mesh.used i
    obtain ⟨x,rfl⟩ := H.mesh.first ⟨i,m⟩
    obtain ⟨y,rfl⟩ := H.mesh.last ⟨i,m⟩
    exact ⟨x,y,m⟩
  other _ _ _ h := H.mesh.other h (H.closed _ _)
  turn _ _ _ := H.turn
  polygon _ _ _ _ _ := H.polygon
  link _ _ _ := H.link

theorem count [Finite V] : (arrows F).ncard = 2 * G.edgeSet.ncard := by
  let _ := Fintype.ofFinite V
  have bij : Set.BijOn (fun d : G.Dart => (η d.fst,η d.snd)) Set.univ (arrows F) := by
    refine ⟨fun d _ => (H.sides _ _).mpr d.adj,?_,?_⟩
    · intro d _ b _ eq
      exact Dart.ext _ _ (Prod.ext (H.inj (Prod.mk.inj eq).1) (H.inj (Prod.mk.inj eq).2))
    rintro ⟨a,b⟩ (m : Side F a b)
    obtain ⟨x,rfl⟩ := H.mesh.first m
    obtain ⟨y,rfl⟩ := H.mesh.last m
    exact ⟨⟨(x,y),(H.sides x y).mp m⟩,Set.mem_univ _,rfl⟩
  rw [← bij.ncard_eq,Set.ncard_univ,Nat.card_eq_fintype_card,G.dart_card_eq_twice_card_edges,
    ← G.coe_edgeFinset,Set.ncard_coe_finset]

theorem euler [Finite V] : Nat.card V + Nat.card J + d = G.edgeSet.ncard + 2 := by
  have e := H.mesh.euler
  rw [← Set.image_univ,Set.ncard_image_of_injective _ H.inj,Set.ncard_univ,H.count] at e
  omega

#print axioms count
#print axioms euler
#print axioms Whole
#print axioms across
#print axioms turn
#print axioms polygon
#print axioms link
#print axioms connected
#print axioms tiles

end Whole
end GNRS.Depth
