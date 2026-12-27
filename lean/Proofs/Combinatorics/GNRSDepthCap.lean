import Proofs.Combinatorics.GNRSDepthSphereEuler

/-!
# The one-pole cap of a polygonal disk

Use the original finite indexing of the prescribed sites. The
vortex transaction test will therefore use precisely the original
linear order and the original vertices. The base adds only cyclic
rim edges to the graph supplied by the disk.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc
namespace Circle
variable {G : SimpleGraph V} {S : Set V} {F : Set (List V)} {n : ℕ} {f : Fin n → V}
  (P : Disc.Patch G S (List.ofFn f) F)


theorem nodes_eq (f : Fin n → V) : nodes (List.ofFn f) = Set.range f := by
  ext
  simp [Set.mem_range]

theorem succ {i j : Fin n} (h : i.val + 1 = j.val) :
    Next (List.ofFn f) (f i) (f j) := by
  let b : Fin (List.ofFn f).length := ⟨i.val,by simp⟩
  let c : Fin (List.ofFn f).length := ⟨j.val,by simp⟩
  simpa [b,c] using Next.get (List.ofFn f) b c h

def site (f : Fin n → V) (i : Fin n) : nodes (List.ofFn f) :=
  ⟨f i,by rw [nodes_eq]; exact Set.mem_range_self i⟩

include P

theorem exactSite (t : nodes (List.ofFn f)) : ∃! i, site f i = t := by
  have ht : t.val ∈ Set.range f := (nodes_eq f).subset t.property
  obtain ⟨j,e⟩ := ht
  refine ⟨j,Subtype.ext e,?_⟩
  intro i h
  have eq : f i = t.val := congrArg Subtype.val h
  exact (List.nodup_ofFn.mp P.nd) (eq.trans e.symm)

/-- Preserve the input order at the fresh pole. -/
def rings : Rings V where
  F := perimeter G (List.ofFn f)
  Y := S
  T := nodes (List.ofFn f)
  inside := P.inside
  q := 1
  π := owner
  n _ := n
  positive _ := by
    have h := P.long
    rw [List.length_ofFn] at h
    omega
  site _ := site f
  owner _ _ := Subsingleton.elim _ _
  exactSite := exactSite P
  connected := connected P

variable [Finite V]

theorem aligned : (rings P).Aligned (closed P).listing.tiles := by
  intro i b c e
  have eq : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst i
  exact corner P ⟨f b,P.inside (site f b).property⟩ ⟨f c,P.inside (site f c).property⟩
    (succ e)

/-- Genus zero and one pole, retaining the original port list. -/
def cap : Cap V 0 1 :=
  let _ : Finite (capped (List.ofFn f) F) := (faces P).finite
  (rings P).cap (closed P).listing.tiles (aligned P) le_rfl le_rfl (characteristic P)

theorem ports : (cap P).T = Set.range f := nodes_eq f

theorem entry (i : Fin 1) (b : Fin n) : ((cap P).site i b : V) = f b := rfl

theorem base : G ≤ (cap P).F := contains

#print axioms nodes_eq
#print axioms succ
#print axioms site
#print axioms exactSite
#print axioms rings
#print axioms aligned
#print axioms cap
#print axioms ports
#print axioms entry
#print axioms base

end Circle
end GNRS.Depth
