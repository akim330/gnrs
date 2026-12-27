import Proofs.Combinatorics.GNRSDepthListing
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Closing an oriented patch

When an oriented family of simple polygons uses precisely the darts
of a graph, every edge receives exactly two distinct polygons. There
are no extra directed edges on unused labels. The dart count uses
Mathlib's handshaking lemma. The map thus preserves the number of
listed faces and the Euler identity.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {J A B : Type*} {G : SimpleGraph V}
open Relation

open Disc
variable {L : List A} {x y z : A}


/-- A full drawing with ambient vertex labels and oriented faces. -/
structure Closed (G : SimpleGraph V) (η : V → A) (F : Set (List A)) : Prop extends Faces F where
  inj : Function.Injective η
  active : ∀ ⦃x y⦄, Uses F x y → ∃ v, η v = x
  uses : ∀ x y, Uses F (η x) (η y) ↔ G.Adj x y

namespace Closed
variable {η : V → A} {F : Set (List A)} (D : Closed G η F)
include D

theorem listed (f : F) (a : A) (h : a ∈ f.val) : ∃ v, η v = a := by
  obtain ⟨b,g⟩ := Next.out ((show 2 ≤ 3 by decide).trans (D.size _ f.property)) h
  exact D.active ⟨_,f.property,g⟩

theorem edge {f : F} {x y : V} (h : Border f.val (η x) (η y)) : G.Adj x y := by
  rcases h with h | h
  · exact (D.uses x y).mp ⟨_,f.property,h⟩
  exact ((D.uses y x).mp ⟨_,f.property,h⟩).symm

theorem pair {f : F} {x y : V} (h : Border f.val (η x) (η y)) :
    ∃! k : F, Border k.val (η x) (η y) ∧ k ≠ f := by
  obtain ⟨l,hl,lr⟩ := (D.uses x y).mpr (D.edge h)
  obtain ⟨r,hr,rl⟩ := (D.uses y x).mpr (D.edge h).symm
  let a : F := ⟨l,hl⟩
  let b : F := ⟨r,hr⟩
  have ne : a ≠ b := by
    intro e
    have eq : l = r := congrArg Subtype.val e
    subst r
    exact lr.asymm (D.simple _ hl) (D.size _ hl) rl
  have both (u : F) : Border u.val (η x) (η y) ↔ u = a ∨ u = b := by
    refine ⟨?_,?_⟩
    · exact fun k => k.imp (fun g => Subtype.ext (D.unique u.property hl g lr))
        (fun g => Subtype.ext (D.unique u.property hr g rl))
    rintro (rfl | rfl)
    · exact .inl lr
    exact .inr rl
  rcases (both f).mp h with rfl | rfl
  · exact ⟨b,⟨.inr rl,ne.symm⟩,fun u e => ((both u).mp e.1).resolve_left e.2⟩
  exact ⟨a,⟨.inl lr,ne⟩,fun u e => ((both u).mp e.1).resolve_right e.2⟩

/-- Forget the choice of face orientations. -/
theorem listing : Listing G η (fun f : F => f.val) where
  inj := D.inj
  active := D.listed
  simple f := D.simple _ f.property
  long f := D.size _ f.property
  edge _ _ _ := D.edge
  cover x y e := by
    obtain ⟨f,hf,h⟩ := (D.uses x y).mpr e
    exact ⟨⟨f,hf⟩,.inl h⟩
  pair _ _ _ := D.pair
  link x y z h k := by
    have join := D.vertex (.inl ((D.uses _ _).mpr h)) (.inl ((D.uses _ _).mpr k))
    refine EqvGen.mono ?_ _ _ join
    rintro _ _ ⟨f,hf,g,l⟩
    exact ⟨⟨f,hf⟩,.inr g,.inl l⟩

theorem count [Finite V] : (darts F).ncard = 2 * G.edgeSet.ncard := by
  let _ := Fintype.ofFinite V
  have bij : Set.BijOn (fun d : G.Dart => (η d.fst,η d.snd)) Set.univ (darts F) := by
    refine ⟨fun d _ => (D.uses _ _).mpr d.adj,?_,?_⟩
    · intro d _ b _ eq
      exact Dart.ext _ _ (Prod.ext (D.inj (Prod.mk.inj eq).1) (D.inj (Prod.mk.inj eq).2))
    rintro ⟨x,y⟩ (h : Uses F x y)
    obtain ⟨u,rfl⟩ := D.active h
    obtain ⟨f,hf,h⟩ := h
    obtain ⟨v,rfl⟩ := D.listed ⟨f,hf⟩ y h.right
    exact ⟨⟨(u,v),(D.uses u v).mp ⟨f,hf,h⟩⟩,Set.mem_univ _,rfl⟩
  rw [← bij.ncard_eq,Set.ncard_univ,Nat.card_eq_fintype_card,G.dart_card_eq_twice_card_edges,
    ← G.coe_edgeFinset,Set.ncard_coe_finset]

#print axioms Closed
#print axioms listed
#print axioms edge
#print axioms pair
#print axioms listing
#print axioms count

end Closed
end GNRS.Depth
