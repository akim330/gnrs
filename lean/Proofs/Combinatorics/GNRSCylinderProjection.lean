import Proofs.Combinatorics.GNRSCylinderSurvives
import Proofs.Combinatorics.GNRSEarCompress
import Proofs.Combinatorics.GNRSDiscEmbedding

/-!
# A cylindrical grid in an actual polygonal patch

Intersecting a connected set with the retained torso preserves
connectivity when the intersection is nonempty. Project a contact
by looking at the transition between the two retained sets inside
the union. The whole cylinder minus its last row survives, with
its original column indexing and witnesses at the perimeter.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set

variable {V : Type*} {n p : ℕ} {G H : SimpleGraph V} {M : Grid.Model H n}
  {D K S C : Set V} {f : Fin p → V} {x y : V} {i j l : Fin n}

open Boundary


variable {A B : Set V} {u v : Fin n × Fin n}

lemma projected_contact (a : A ⊆ D) (b : B ⊆ D) (ca : (H.induce A).Connected)
    (cb : (H.induce B).Connected) (ab : Touch H A B) (d : Disjoint A B)
    (ma : (A ∩ K).Nonempty) (mb : (B ∩ K).Nonempty) :
    Touch (torso H (D \ K)) (A ∩ K) (B ∩ K) := by
  obtain ⟨x,hx⟩ := ma
  obtain ⟨y,hy⟩ := mb
  have dis := d.mono (inter_subset_left (t := K)) (inter_subset_left (t := K))
  have cover : (A ∪ B) ∩ K ⊆ A ∩ K ∪ B ∩ K := by rw [union_inter_distrib_right]
  obtain ⟨u,⟨_,hu⟩,v,⟨_,hv⟩,link⟩ :=
    transition (ab.join ca cb) ⟨.inl hx.1,hx⟩ ⟨.inr hy.1,hy⟩ dis cover
  exact ⟨u,hu,v,hv,fun eq => Set.disjoint_left.mp d hu.1 (eq.symm ▸ hv.1),
    link.mono (sdiff_subset_sdiff_left (union_subset a b))⟩

/-- A rectangular array with an arbitrary number of layers and
a fixed cyclic ordering of the columns. Higher row indices are
farther from the original boundary. -/
structure Drum (H : SimpleGraph V) (K : Set V) (f : Fin p → V) (n d : ℕ) where
  cell : ℕ → Fin n → Set V
  inside : ∀ i < d, ∀ j, cell i j ⊆ K
  conn : ∀ i < d, ∀ j, (H.induce (cell i j)).Connected
  sep : ∀ i < d, ∀ k < d, ∀ j l, i ≠ k ∨ j ≠ l → Disjoint (cell i j) (cell k l)
  across : ∀ i < d, ∀ j l, Boundary.Next j l → Touch H (cell i j) (cell i l)
  along : ∀ i, i+1 < d → ∀ j, Touch H (cell i j) (cell (i+1) j)
  order : ∃ g : Fin n → Fin p, StrictMono g ∧ ∀ j, f (g j) ∈ cell 0 j
  deep : ∀ i < d, 0 < i → ∀ j, Disjoint (cell i j) (Set.range f)

namespace Cylinder

variable [Finite V] (c : Cylinder D f M) (keep : Set.range f ⊆ K) (small : Small H D K)

include c keep small in
lemma project_edge (hu : u.1.val+1 < n) (hv : v.1.val+1 < n)
    (ne : u ≠ v) (t : Touch H (M.branch u) (M.branch v)) :
    Touch (torso H (D \ K)) (M.branch u ∩ K) (M.branch v ∩ K) :=
  projected_contact (c.inside _) (c.inside _) (M.connected _) (M.connected _) t
    (M.disjoint u v ne) (c.survives keep small hu _) (c.survives keep small hv _)

/-- The retained vertices of all but the last row. -/
def row (c : Cylinder D f M) (i : ℕ) : Fin n :=
  if h : i < n then ⟨i,h⟩ else ⟨0,by have := c.size; omega⟩

omit [Finite V] in
include c in
lemma row_val {i : ℕ} (hi : i < n) : (c.row i).val = i := by
  simp [row,hi]

def project : Drum (torso H (D \ K)) K f n (n-1) where
  cell i j := M.branch (c.row i,j) ∩ K
  inside _ _ _ := inter_subset_right
  conn i hi j := Ear.project (c.inside _) (M.connected _)
    (c.survives keep small (i := c.row i) (by rw [c.row_val (by omega)]; omega) j)
  sep i hi k hk j l ne := by
    apply Disjoint.mono inter_subset_left inter_subset_left (M.disjoint _ _ ?_)
    simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,c.row_val (show i < n by omega),
      c.row_val (show k < n by omega)]
    omega
  across i hi j l e := by
    have lt : (c.row i).val + 1 < n := by rw [c.row_val (by omega)]; omega
    apply c.project_edge keep small lt lt _ (c.across _ e)
    have := c.size
    unfold Boundary.Next at e
    simp only [ne_eq,Prod.mk.injEq]
    omega
  along i hi j := by
    have r := c.row_val (show i < n by omega)
    have s := c.row_val (show i+1 < n by omega)
    apply c.project_edge keep small _ _ _ (Flat.along M j (.inl (by rw [r,s])))
    all_goals simp only [ne_eq,Prod.mk.injEq]; omega
  order := by
    have := c.size
    obtain ⟨g,s,h⟩ := c.order
    exact ⟨g,s,fun j => ⟨h _ (c.row_val (by omega)) j,keep ⟨_,rfl⟩⟩⟩
  deep i hi pos j := (c.deep (c.row i) j (by rw [c.row_val (by omega)]; exact pos)).mono_left
    inter_subset_left


#print axioms project_edge
#print axioms row
#print axioms row_val
#print axioms project

end Cylinder
#print axioms projected_contact
#print axioms Drum
end GNRS.Flat
