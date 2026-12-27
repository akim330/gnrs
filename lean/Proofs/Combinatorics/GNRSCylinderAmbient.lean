import Proofs.Combinatorics.GNRSCylinderSphere
import Proofs.Combinatorics.GNRSCylinderRealize
import Proofs.Combinatorics.GNRSColumnGeometryPlanar
import Proofs.Combinatorics.GNRSDepthBiclique
import Proofs.Combinatorics.GNRSDepthQuiet

/-!
# A flat part of the actual compressed graph

Inside the disk add missing perimeter edges to obtain a planar
graph P on K. These extra edges certify access and separation
but must never be used as real edges when building minors. Away
from the old perimeter P and the nonexceptional graph agree.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

/-- P contains the capped perimeter R. Its edges based off R
correspond exactly to real edges avoiding the exceptions Z. -/
structure Casing (G P : SimpleGraph V) (Z K R : Set V) : Prop where
  clean : Disjoint K Z
  subset : R ⊆ K
  reach : Disc.Access P K R
  outer : (P.induce R).Connected
  ends : ∀ ⦃x y⦄, P.Adj x y → x ∈ K
  real : ∀ ⦃x y⦄, x ∈ K → x ∉ R → P.Adj x y → G.Adj x y
  full : ∀ ⦃x y⦄, x ∈ K → x ∉ R → y ∉ Z → G.Adj x y → P.Adj x y

namespace Disk

variable (b : Disk G Z D f G) (sub : K ⊆ D)
  (small : Disc.Small G D K)
  (w : Disc.Patch (Disc.torso G (D \ K)) K (List.ofFn f) F)

/-- All vertices except the pieces removed in the old disk. -/
def saved (K D : Set V) := K ∪ Dᶜ

/-- Every completed edge is supported by an actual deleted piece. -/
def host (G : SimpleGraph V) (K D Z : Set V) := Surface.actual G (saved K D) Z

/-- The planar graph used only for topology and order. -/
def planeGraph (G : SimpleGraph V) (K D : Set V) (f : Fin p → V) :=
  Steiner.internal (Circle.perimeter (Disc.torso G (D \ K)) (List.ofFn f)) K

include b in
lemma host_edge : (host G K D Z).Adj x y ↔
    (Disc.torso G (D \ K)).Adj x y ∧ x ∈ saved K D ∪ Z ∧ y ∈ saved K D ∪ Z := by
  have e : (saved K D ∪ Z)ᶜ = D \ K := by
    ext u
    have h := fun (a : u ∈ D) => Set.disjoint_left.mp b.clean a
    simp only [saved,mem_compl_iff,mem_union,mem_sdiff]
    tauto
  unfold host Surface.actual
  rw [e]
  rfl

include w in
lemma rim_circuit : Circuit (planeGraph G K D f) (List.ofFn f) := by
  refine ⟨w.nd,w.long,?_⟩
  intro x y e
  exact ⟨⟨e.ne w.nd,.inr (.inl e)⟩,w.inside e.left,w.inside e.right⟩

lemma edge (hx : x ∈ K) (hy : y ∈ K) (e : (Disc.torso G (D \ K)).Adj x y) :
    (planeGraph G K D f).Adj x y := ⟨Circle.contains e,hx,hy⟩

include b sub w in
theorem casing : Casing (host G K D Z) (planeGraph G K D f) Z K (Set.range f) := by
  have keep := Depth.Boundary.ports w
  refine ⟨b.clean.mono_left sub,keep,?_,?_,fun _ _ e => e.2.1,?_,?_⟩
  · intro x hx
    obtain ⟨y,mem,A,s,c,hx',hy⟩ := w.access x hx
    rw [Circle.nodes_eq] at mem
    exact ⟨y,mem,A,s,c.mono (fun u v e => edge (s u.property) (s v.property) e),hx',hy⟩
  · rw [← Circle.nodes_eq]
    exact (rim_circuit w).connected
  · intro x y _ off e
    apply (b.host_edge).mpr
    have no : x ∉ nodes (List.ofFn f) := by rwa [Circle.nodes_eq]
    exact ⟨e.1.2.resolve_right (fun m => no m.left),.inl (.inl e.2.1),.inl (.inl e.2.2)⟩
  intro x y hx off nz e
  obtain ⟨old,_,live⟩ := b.host_edge.mp e
  have yd : y ∈ D := by
    rcases old.2 with a|⟨C,s,h⟩
    · exact (b.closed x (sub hx) off y nz a).1
    obtain ⟨u,m,a⟩ := h.right
    exact (b.closed u (s m).1 (fun h => (s m).2 (keep h)) y nz a.symm).1
  exact edge hx ((live.resolve_right nz).resolve_right (fun bad => bad yd)) old

include w in
theorem rotation [Fintype V] : Nonempty (Column.Rotation (planeGraph G K D f)) := by
  have live : (Circle.cap w).T.Nonempty := by
    rw [Circle.ports]
    have := w.long
    rw [List.length_ofFn] at this
    exact ⟨_,⟨⟨0,by omega⟩,rfl⟩⟩
  exact Column.rotation_of_excluded ((Circle.cap w).planar live)

include b sub small w in
theorem protect [Finite V] (apex : Z.ncard ≤ a) (absent : ¬ Problem.Minor (⊤ : SimpleGraph (Fin t)) G) :
    Compression G (host G K D Z) (saved K D ∪ Z) (a+3) ∧
    Surface.NoBiclique (host G K D Z) Z t := by
  have bound : Depth.Boundary G Z D f G := b.closed
  have h := bound.system w sub small
  have u : Surface.Trimming (fun _ : Fin 1 => List.ofFn f) (fun _ => exterior D f)
      (fun _ => outside G Z D G) (fun _ => exterior D f) := by
    refine ⟨fun _ => ?_,fun _ => Subset.rfl,?_⟩
    · rw [Circle.nodes_eq]
      exact subset_union_right
    intro _ C s c
    obtain ⟨x,hx⟩ := Disc.inhabited c
    exact ((s hx).2 (s hx).1).elim
  have eq : unionCells K (fun _ : Fin 1 => exterior D f) = saved K D := by
    ext x
    constructor
    · rintro (m|⟨_,h'|h'⟩)
      · exact .inl m
      · exact .inr h'
      exact .inl (Depth.Boundary.ports w h')
    rintro (m|m)
    · exact .inl m
    exact .inr ⟨0,.inl m⟩
  unfold host
  rw [← eq]
  exact ⟨h.actual_compression u apex,h.actual_excludes u (.of_clique absent Z)⟩

#print axioms saved
#print axioms host
#print axioms planeGraph
#print axioms host_edge
#print axioms rim_circuit
#print axioms edge
#print axioms casing
#print axioms rotation
#print axioms protect

end Disk
#print axioms Casing
end GNRS.Flat
