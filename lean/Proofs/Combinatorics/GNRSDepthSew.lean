import Proofs.Combinatorics.GNRSDepthInterval

/-!
# Sewing a layer directly from its boundary arcs

The seam test on two sets of listed open sides suffices. All
interior repeated edges are handled by the mesh construction.
A single nontrivial common arc keeps the Euler parameter and
replaces just that interval. Other holes may be left untouched.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc List
variable {L M N A B C D U O : List V} {x y a b c r : V}

variable {P : List V}

variable {S T : Set V} {R R' F : Set (List V)} {d n r₀ : ℕ} {G : SimpleGraph V}


theorem rim_insert : Rim (insert L R) x y ↔ Border L x y ∨ Rim R x y := by
  simp [Rim]

/-- Incidences of the listed boundaries alone. -/
structure Sewing (S T : Set V) (R R' : Set (List V)) (L : List V) (r : ℕ) : Prop where
  common : (S ∩ T).Nonempty
  meet : ∀ ⦃x⦄, x ∈ S → x ∈ T → ∃ y, Rim R x y ∧ Border L x y
  update : ∀ x y, Rim R' x y ↔
    (Rim R x y ∧ ¬Border L x y) ∨ (Border L x y ∧ ¬Rim R x y)
  paths : {p : V × V | Rim R p.1 p.2 ∧ Border L p.1 p.2}.ncard + 2*r = 2*(S ∩ T).ncard

/-- Attach the incoming disk without losing any of its old
adjacencies, or those of the surface already constructed. -/
theorem Surface.sew [Finite V] (A : Surface S R d) (D : Disc.Patch G T L F)
    (h : Sewing S T R R' L r₀) (eq : n+1 = d+r₀) :
    ∃ B : Surface (S ∪ T) R' n, ∀ x y, B.Edge x y ↔ A.Edge x y ∨ Side (polygons F) x y := by
  have k : Stitch S T R R' (polygons F) := by
    refine ⟨h.common,?_,?_⟩
    · intro x hx ht
      obtain ⟨y,a,b⟩ := h.meet hx ht
      exact ⟨y,a,(Polygons.border D).mpr b⟩
    intro x y
    simp only [Polygons.border D,h.update]
  apply A.band (Polygons.mesh D) k rfl _ eq
  simpa only [sharedSides,Polygons.border D] using h.paths

namespace Interval
variable (h : Interval L P U O a c) (both : S ∩ T = nodes (segment a U c))
  (off : ∀ x y, Rim R x y → x ∉ T)
  (inside : nodes (P.reverse ++ U) ⊆ T)
include h off inside

theorem full_seam :
    Rim (insert L R) x y ∧ Border (P.reverse ++ U) x y ↔ Along (segment a U c) x y := by
  rw [rim_insert,← h.shared]
  refine ⟨?_,fun e => ⟨.inl e.1,e.2⟩⟩
  rintro ⟨left,right⟩
  exact ⟨left.resolve_right (fun e => off _ _ e (inside right.left)),right⟩

theorem next_holes (x y : V) :
    Rim (insert (P ++ O) R) x y ↔
      (Rim (insert L R) x y ∧ ¬Border (P.reverse ++ U) x y) ∨
      (Border (P.reverse ++ U) x y ∧ ¬Rim (insert L R) x y) := by
  rw [rim_insert,rim_insert,h.update]
  by_cases m : Rim R x y
  · have neg : ¬Border (P.reverse ++ U) x y := fun e => off _ _ m (inside e.left)
    simp [neg,m]
  simp [m]

include both

theorem sewing [Finite V] :
    Sewing S T (insert L R) (insert (P ++ O) R) (P.reverse ++ U) 1 := by
  refine ⟨?_,?_,h.next_holes off inside,?_⟩
  · rw [both]
    exact ⟨a,List.mem_cons_self⟩
  · intro x xs xt
    obtain ⟨y,m⟩ := Along.incident segment_length
      (mem_nodes.mp (both.subset (show x ∈ S ∩ T from ⟨xs,xt⟩)))
    exact ⟨y,(h.full_seam off inside).mpr m⟩
  have eq : {p : V × V | Rim (insert L R) p.1 p.2 ∧ Border (P.reverse ++ U) p.1 p.2} =
      alongDarts (segment a U c) := by
    ext
    exact h.full_seam off inside
  rw [eq,both]
  exact Along.count h.simple (by simp [segment])

end Interval

/-- One interval replacement. Its direction is immaterial. -/
theorem Surface.extend [Finite V] (A : Surface S (insert L R) d)
    (D : Disc.Patch G T (P.reverse ++ U) F) (h : Interval L P U O a c)
    (both : S ∩ T = nodes (segment a U c)) (off : ∀ x y, Rim R x y → x ∉ T) :
    ∃ B : Surface (S ∪ T) (insert (P ++ O) R) d,
      ∀ x y, B.Edge x y ↔ A.Edge x y ∨ Side (polygons F) x y :=
  A.sew D (h.sewing both off D.inside) rfl

#print axioms rim_insert
#print axioms Sewing
#print axioms Surface.sew
#print axioms Interval.full_seam
#print axioms Interval.next_holes
#print axioms Interval.sewing
#print axioms Surface.extend

end GNRS.Depth
