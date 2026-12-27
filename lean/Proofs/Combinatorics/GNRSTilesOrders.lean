import Proofs.Combinatorics.GNRSTilesOpen
import Proofs.Combinatorics.GNRSDepthAssignment

/-!
# Perimeters after surgery on selected holes

Keep all passive indices. The incoming lists are disjoint from
them because the surviving old vertices lie on selected rims and
the inserted part meets no passive rim. The original selected
indices can be used for both strips in a handle.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Disc GNRS.Tiles Strip List

universe u
variable {V : Type u} {G H P : SimpleGraph V}
  {S T K D : Set V} {d n q m : ℕ} {A B C F : Set (List V)}
  {L M N X Y U O W Z I J I' J' W' : List V} {a b c r e f g h x y : V}

variable {p : Fin q → List V} {u v : Fin n → List V} {J₀ : Set (Fin q)}
  {i j : Fin q}

open Surface Surface.System

namespace Perimeters
variable (s : Perimeters p)
include s

theorem clear (off : ∀ x y, Rim (p '' J₀ᶜ) x y → x ∉ T) :
    Disjoint (exposed (p '' J₀ᶜ)) T := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨_,⟨i,m,rfl⟩,h⟩
  obtain ⟨y,e⟩ := Next.out ((show 2 ≤ 3 by decide).trans (s.long i)) h
  exact off x y ⟨_,⟨i,m,rfl⟩,.inl e⟩

theorem outside (J₀ : Set (Fin q)) :
    Disjoint (exposed (p '' J₀ᶜ)) (exposed (p '' J₀)) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨_,⟨i,m,rfl⟩,h⟩ ⟨_,⟨j,t,rfl⟩,g⟩
  exact m ((s.unique h g).symm ▸ t)

theorem install (a : Perimeters u)
    (ok : Disjoint (exposed (p '' J₀ᶜ)) (exposed (Set.range u))) :
    Perimeters (revise J₀ p u) := by
  constructor
  · intro k
    obtain ⟨i|i,rfl⟩ := (index J₀ n).surjective k
    · rw [old]
      exact s.nd _
    rw [add]
    exact a.nd _
  · intro k
    obtain ⟨i|i,rfl⟩ := (index J₀ n).surjective k
    · rw [old]
      exact s.long _
    rw [add]
    exact a.long _
  intro k l x h g
  obtain ⟨i|i,rfl⟩ := (index J₀ n).surjective k <;>
    obtain ⟨j|j,rfl⟩ := (index J₀ n).surjective l
  · rw [old] at h g
    exact congrArg _ (congrArg Sum.inl (Subtype.ext (s.unique h g)))
  · rw [old] at h
    rw [add] at g
    exact (Set.disjoint_left.mp ok ⟨_,⟨i,i.property,rfl⟩,h⟩ ⟨_,⟨j,rfl⟩,g⟩).elim
  · rw [add] at h
    rw [old] at g
    exact (Set.disjoint_left.mp ok ⟨_,⟨j,j.property,rfl⟩,g⟩ ⟨_,⟨i,rfl⟩,h⟩).elim
  rw [add] at h g
  exact congrArg _ (congrArg Sum.inr (a.unique h g))

theorem revised (a : Perimeters u) (off : ∀ x y, Rim (p '' J₀ᶜ) x y → x ∉ T)
    (sub : exposed (Set.range u) ⊆ exposed (p '' J₀) ∪ T) :
    Perimeters (revise J₀ p u) :=
  s.install a ((Set.disjoint_union_right.mpr ⟨s.outside J₀,s.clear off⟩).mono_right sub)

#print axioms clear
#print axioms outside
#print axioms install
#print axioms revised

end Perimeters

namespace Surface

/-- Restore the same index convention used for cell replacement. -/
def updated (s : Surface S (F ∪ p '' J₀ᶜ) d) (eq : Set.range u = F) :
    Surface S (Set.range (revise J₀ p u)) d :=
  s.reindex (by rw [range_eq,eq])

#print axioms updated

end Surface
end GNRS.Depth
