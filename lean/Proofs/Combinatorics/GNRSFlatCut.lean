import Proofs.Combinatorics.GNRSFlatShadow
import Proofs.Combinatorics.GNRSCylinderApex

/-!
# Cutting a disk inside a planar torso

Contract the retained part of a connected exterior band in the planar
torso. Its neighbors have a common cyclic order. In the original graph
discard the band together with all discarded components incident with
it. Only the ordered neighbors can have an edge out of the remaining
disk. We also record a test ensuring a prescribed core stays strictly
inside that disk.
-/

namespace GNRS.Flat
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {H K R A W Z : Set V} {x : V}

/-- The vertex x reaches the exterior band R using at most one
connected piece outside K and the two endpoints. The possibility of
an empty piece accounts for a direct edge or for equal endpoints. -/
def OneFlap (G : SimpleGraph V) (H K R : Set V) (x : V) : Prop :=
  ∃ y ∈ R, ∃ B ⊆ H \ K, (B.Nonempty → (G.induce B).Connected) ∧
    (G.induce (insert x (insert y B))).Connected

/-- Every port of the torso satisfies the reachability test. -/
theorem OneFlap.of_port
    (hx : x ∈ ports (torso G (H \ K)) (K \ (R ∩ K)) (R ∩ K)) :
    OneFlap G H K R x := by
  obtain ⟨_,y,hy,_,e⟩ := hx
  rcases e with edge | ⟨B,b,c,⟨u,hu,e⟩,v,hv,d⟩
  · exact ⟨y,hy.1,∅,empty_subset _,fun h => (Set.not_nonempty_empty h).elim,
      by rw [show insert y (∅ : Set V) = {y} by ext; simp]; exact insert_connected (point G y) rfl edge⟩
  exact ⟨y,hy.1,B,b,fun _ => c,
    insert_connected (insert_connected c hv d) (.inr hu) e⟩

/-- The connected exterior part A consists of retained band vertices
and pieces off K. Every one of its vertices reaches the band. -/
theorem OneFlap.of_part (sub : A ⊆ H \ (K \ (R ∩ K))) (conn : (G.induce A).Connected)
    (meet : (A ∩ K).Nonempty) (hx : x ∈ A) : OneFlap G H K R x := by
  have outer : A ∩ K ⊆ R := fun _ h => by_contra fun n =>
    (sub h.1).2 ⟨h.2,fun e => n e.1⟩
  by_cases kx : x ∈ K
  · refine ⟨x,outer ⟨hx,kx⟩,∅,empty_subset _,fun h => (Set.not_nonempty_empty h).elim,?_⟩
    rw [insert_idem]
    rw [show insert x (∅ : Set V) = {x} by ext; simp]
    exact point G x
  have h : x ∈ A \ K := ⟨hx,kx⟩
  obtain ⟨u,hu,y,hy,e⟩ := part_exit conn h meet
  have c := part_connected G h
  have b : part G (A \ K) x ⊆ H \ K :=
    (part_sub G _ _).trans (sdiff_subset_sdiff_left (sub.trans sdiff_subset))
  refine ⟨y,outer hy,_,b,fun _ => c,?_⟩
  rw [insert_eq_of_mem (show x ∈ insert y (part G (A \ K) x) from .inr (mem_part G h))]
  exact insert_connected c hu e.symm

/-- Work in the original graph after the torso has been ordered.
Connectivity of R projects to the torso by the shadow lemma. -/
theorem cut_disk [Finite V] {L : List V} {F : Set (List V)}
    (patch : Disc.Patch (torso G (H \ K)) K L F) (kh : K ⊆ H)
    (rh : R ⊆ H) (rc : (G.induce R).Connected) (meet : (R ∩ K).Nonempty)
    (clean : Disjoint H Z)
    (closed : ∀ u ∈ H, u ∉ R → ∀ v ∉ Z, G.Adj u v → v ∈ H)
    (wh : W ⊆ H) (safe : ∀ x ∈ W, ¬ OneFlap G H K R x) :
    ∃ (D : Set V) (p : ℕ) (f : Fin p → V),
      Disk G Z D f G ∧ W ⊆ D \ range f ∧ Disjoint D R := by
  obtain ⟨p,f,inj,eq,nc⟩ := patch.around inter_subset_right (shadow rh rc meet)
  obtain ⟨z,hz⟩ := meet
  let U := H \ (K \ (R ∩ K))
  let A := part G U z
  let D := H \ A
  have ru : R ⊆ U := fun _ h => ⟨rh h,fun e => e.2 ⟨h,e.1⟩⟩
  have ra : R ⊆ A := fun _ h => Via.along rc ru hz.1 h
  have au : A ⊆ U := part_sub G _ _
  have conn : (G.induce A).Connected := part_connected G (ru hz.1)
  have touch : (A ∩ K).Nonempty := ⟨z,ra hz.1,hz.2⟩
  have dr : Disjoint D R := Set.disjoint_left.mpr (fun _ h k => h.2 (ra k))
  have port (i) := eq.subset (Set.mem_range_self i)
  refine ⟨D,p,f,⟨inj,fun i => ⟨kh (port i).1.1,fun h => (au h).2 (port i).1⟩,
    clean.mono_left sdiff_subset,le_rfl,?_,?_⟩,?_,dr⟩
  · intro x hx internal y free e
    have hy := closed x hx.1 (Set.disjoint_left.mp dr hx) y free e
    refine ⟨⟨hy,?_⟩,e⟩
    intro outside
    have contact : x ∈ K \ (R ∩ K) := by
      by_contra bad
      exact hx.2 (part_closed outside ⟨hx.1,bad⟩ e.symm)
    exact internal (eq.symm.subset (ports_after au conn touch ⟨contact,y,outside,e⟩))
  · exact unshadow sdiff_subset (dr.mono_right inter_subset_left) (fun i => (port i).1.1) nc
  intro x hx
  exact ⟨⟨wh hx,fun h => safe x hx (OneFlap.of_part au conn touch h)⟩,
    fun h => safe x hx (OneFlap.of_port (eq.subset h))⟩

#print axioms OneFlap.of_port
#print axioms OneFlap.of_part
#print axioms cut_disk

end GNRS.Flat
