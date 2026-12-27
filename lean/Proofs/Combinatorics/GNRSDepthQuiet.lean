import Proofs.Combinatorics.GNRSDepthSystemCentral

/-!
# The local structure theorem without large crooked transactions

The disk accounts for all edges at its nonperimeter vertices.
Apply the cylindrical rendition theorem to the entire exterior.
Both sides may require separate three-attachment compressions.
Every original boundary vertex survives in the resulting center.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Structure Set

variable {V : Type*} {G H F : SimpleGraph V} {U S Z B C D T : Set V}
  {a g p k q n : ℕ} {x y : V}

variable {f : Fin n → V} {P : Set (List V)}

namespace Boundary

variable (b : Boundary G Z D f H)
  (w : Disc.Patch (Disc.torso H (D \ S)) S (List.ofFn f) P)

/-- Index the original perimeter as the one open cell. -/
def initial [Finite V] :
    Surface S (Set.range (fun _ : Fin 1 => List.ofFn f)) (0+1) :=
  (Polygons.initial w).reindex (by simp)

include b w

lemma system [Finite V] (s : S ⊆ D) (small : Disc.Small H D S) :
    Surface.System G Z (initial w) (fun _ => exterior D f) (fun _ => outside G Z D H) := by
  have keep := ports w
  refine ⟨fun _ _ ne => (ne (Subsingleton.elim (α := Fin 1) _ _)).elim,?_,
    ⟨fun _ => w.nd,fun _ => w.long,fun _ _ _ _ _ => Subsingleton.elim _ _⟩,?_,?_⟩
  · intro i
    rw [Circle.nodes_eq]
    exact Set.Subset.antisymm
      (fun _ u => u.2.resolve_left (fun off => off (s u.1)))
      (fun _ u => ⟨keep u,.inr u⟩)
  · intro x hx y hy e
    rcases b.edges keep x hx y hy e with ⟨sx,sy,g⟩|u
    · exact .inl (Polygons.actual w sx sy (Disc.torso_edge _ g))
    exact .inr ⟨(0 : Fin 1),u⟩
  intro C c
  obtain ⟨sub,sz,cl⟩ := b.holes keep small c
  exact ⟨sub,sz,fun _ hx _ hy ne => Polygons.actual w (sub hx) (sub hy) (cl hx hy ne)⟩

end Boundary

/-- A change between the two standard representations of the
same ordered sequence does not change crookedness. -/
lemma on_list (h : ¬ Ear.Crooked G S f k) :
    ¬ Ear.Crooked G S (List.ofFn f).get k := by
  generalize e : List.ofFn f = L
  have len : n = L.length := by rw [← e,List.length_ofFn]
  subst n
  have eq : f = L.get := by
    apply List.ofFn_injective
    rwa [List.ofFn_get]
  rwa [← eq]

/-- Both the original ports and the apices can be prescribed
regardless of the depth of the full exterior. -/
theorem quiet_center [Finite V] (d : Flat.Disk G Z D f H) (long : 3 ≤ n)
    (apex : Z.ncard ≤ a) (hk : 4 ≤ k)
    (absent : ¬ Ear.Crooked (outside G Z D H) (exterior D f) f k) :
    Central G (Set.range f ∪ Z) a g p (8*k+10) := by
  obtain ⟨T,keep,sub,small,P,w⟩ := d.plane.patch d.distinct d.inside long
  have b : Boundary G Z D f H := d.closed
  obtain ⟨B,F,s,r⟩ := (b.system w sub small).central apex (le_max_left 1 p)
    (Nat.zero_le g) hk (fun _ => on_list absent)
  exact ⟨B,F,(union_subset_union keep Subset.rfl).trans s,r⟩

theorem Central.local_piece [Fintype V] {X : Set V} {r m : ℕ} {M : Grid.Model H m}
    (h : Central G S a g p k) (linked : Grid.WellLinked G X) (track : Flat.Tracks G M X r)
    (hit : Hits M S) (order : a + max 3 (2*(k-1)+1) < r) (size : 2*r ≤ X.ncard) :
    ∃ B F, LocalPiece G Set.univ X (a + max 3 (2*(k-1)+1)) a g p (2*(k-1)+2) B F := by
  obtain ⟨B,F,sub,good,covers,joins⟩ := h
  exact ⟨B,F,local_of_hits linked track (hit.mono sub) order size good covers joins⟩

/-- A tracked cylinder with no crooked transaction of size k
outside gives the requested local piece at Euler genus zero. -/
theorem quiet_disk [Fintype V] {X : Set V} {m r : ℕ} {M : Grid.Model H m}
    (d : Flat.Disk G Z D f H) (c : Flat.Cylinder D f M)
    (apex : Z.ncard ≤ a) (hk : 4 ≤ k)
    (absent : ¬ Ear.Crooked (outside G Z D H) (exterior D f) f k)
    (linked : Grid.WellLinked G X) (track : Flat.Tracks G M X r)
    (order : a + (16*k+19) < r) (size : 2*r ≤ X.ncard) :
    ∃ B F, LocalPiece G Set.univ X (a + (16*k+19)) a 0 1 (16*k+20) B F := by
  obtain ⟨long,hit⟩ := cylinder_hits c
  have h := quiet_center (g := 0) (p := 1) d long apex hk absent
  rw [show 16*k+19 = max 3 (2*(8*k+10-1)+1) by omega,
    show 16*k+20 = 2*(8*k+10-1)+2 by omega]
  exact h.local_piece linked track (hit.mono subset_union_left) (by omega) size


#print axioms Boundary.initial
#print axioms Boundary.system
#print axioms on_list
#print axioms quiet_center
#print axioms Central.local_piece
#print axioms quiet_disk

end GNRS.Depth
