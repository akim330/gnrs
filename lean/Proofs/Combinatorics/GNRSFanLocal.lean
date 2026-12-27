import Proofs.Combinatorics.GNRSFanBasic

/-!
# Localizing the near side of an apex separation

Kawarabayashi, Thomas and Wollan, arXiv:2010.12397,
Step 15 of `secMainLemma_exact.tex`. A small separator misses a whole
layer and at least one spoke from the rim to that layer. Connectedness
puts the whole layer strictly on the rim side. In the other direction,
the connected near side stays strictly inside the missed layer.
-/

namespace GNRS.Fan
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {A B C J U Y : Set V} {z : V} {r : ℕ}

/-- A cut meeting every member of a disjoint family has at least one
distinct vertex per member. Apply this both to layers and to spokes. -/
private lemma misses [Finite V] (P : Fin r → Set V)
    (apart : Pairwise fun i j => Disjoint (P i) (P j)) (small : U.ncard < r) :
    ∃ i, Disjoint (P i) U := by
  by_contra none
  have hit (i : Fin r) : ∃ x, x ∈ P i ∧ x ∈ U :=
    Set.not_disjoint_iff.mp fun h => none ⟨i,h⟩
  choose x mem sub using hit
  have inj : Function.Injective x := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (mem i) (eq.symm ▸ mem j)
  have le := Set.ncard_le_ncard (Set.range_subset_iff.mpr sub)
  rw [Set.ncard_range_of_injective inj,Nat.card_fin] at le
  exact small.not_ge le

/-- An edge starting on the open first side cannot leave the closed
first side. Its other endpoint may be a separator vertex. -/
private lemma step (sep : Grid.Separation G A B) {x y : V} (hx : x ∈ A \ B)
    (e : G.Adj x y) : y ∈ A := by
  have cov : y ∈ A ∪ B := sep.cover.symm ▸ Set.mem_univ y
  by_contra out
  exact sep.apart x hx y ⟨cov.resolve_left out,out⟩ e

/-- Starting in the first side and avoiding the cut places every
vertex of a connected set in the open first side. -/
private lemma inside (sep : Grid.Separation G A B) (conn : (G.induce C).Connected)
    (away : Disjoint C (A ∩ B)) {x : V} (hx : x ∈ C) (start : x ∈ A) :
    C ⊆ A \ B := by
  have strict {u : V} (hu : u ∈ C) (ha : u ∈ A) : u ∈ A \ B :=
    ⟨ha,fun hb => Set.disjoint_left.mp away hu ⟨ha,hb⟩⟩
  exact fun _ hy => Disc.propagate conn (P := fun u => u ∈ A \ B) hx (strict hx start)
    (fun _ _ _ hv e h => strict hv (step sep h e)) hy

/-- A spoke avoiding the cut carries membership in the first side
from the rim to the layer. The layer itself avoids the same cut. -/
private lemma spoke [Finite V] (sep : Grid.Separation G A B) (rim : Y ⊆ A)
    (conn : (G.induce C).Connected) (away : Disjoint C (A ∩ B))
    (paths : Grid.Linkage G Y C r) (small : (A ∩ B).ncard < r) : C ⊆ A \ B := by
  obtain ⟨a,b,p,ends,apart⟩ := paths
  obtain ⟨i,clear⟩ := misses (fun i => {v | v ∈ (p i).support})
    (fun i j ne => Set.disjoint_left.mpr (fun v => apart i j ne v)) small
  have along := inside sep (p i).connected_induce_support clear
    (p i).start_mem_support (rim (ends i).1)
  exact inside sep conn away (ends i).2.1 (along (p i).end_mem_support).1

/-- A connected near side containing the apex lies in the interior
of the prescribed region, apart from the apex itself. It misses the
rim, and taking a single step from it stays in the closed region. -/
theorem Layers.localize [Fintype V] (L : Layers G z Y J U r)
    (sep : Grid.Separation G A B) (small : (A ∩ B).ncard < r)
    (zy : z ∈ A) (yb : Y ⊆ B) (near : (G.induce A).Connected) :
    A ⊆ insert z (J \ U) ∧ Disjoint A Y ∧ ∀ a ∈ A, ∀ w, G.Adj a w → w ∈ insert z J := by
  obtain ⟨C,apart,layers⟩ := L
  obtain ⟨i,miss⟩ := misses C apart small
  obtain ⟨conn,⟨m,hm,link⟩,D,E,cut,boundary,zin,yout,closed,inner⟩ := layers i
  -- Use the rim as the first side when propagating along the spoke.
  have swap : Grid.Separation G B A :=
    ⟨(Set.union_comm B A).trans sep.cover,fun x hx y hy e => sep.apart y hy x hx e.symm⟩
  rw [Set.inter_comm A B] at miss small
  have far := spoke swap yb conn miss link (small.trans_le hm)
  -- Use the layer as the cut when propagating from the apex.
  have clear : Disjoint A (D ∩ E) := by
    rw [← boundary]
    exact Set.disjoint_right.mpr fun _ hx => (far hx).2
  have strict := inside cut near clear zy zin.1
  exact ⟨strict.trans inner,Set.disjoint_left.mpr fun _ ha hy => (yout hy).2 (strict ha).1,
    fun _ ha _ e => closed (step cut (strict ha) e)⟩

#print axioms misses
#print axioms step
#print axioms inside
#print axioms spoke
#print axioms Layers.localize

end GNRS.Fan
