import Proofs.Combinatorics.GNRSChannelRingGuard

/-!
# Keeping rails when the tile graph changes

The old channel may use the graph of an entire annulus while
the new patch keeps only one sector. First build the rails on
the portion missing the opposite sector, then use graph and
support inclusion to restore the seams of the patch.
-/

namespace GNRS.Tiles
open SimpleGraph Set Disc List

variable {V : Type*} {G H J : SimpleGraph V} {S T A B L R X Y : Set V}
  {P Q : List V} {d k : ℕ} {x y : ℕ → V}

/-- Lines and all assigned endpoints are kept unchanged. -/
def Rails.lift (M : Rails G A L R d x y) (sub : A ⊆ S) (edge : G ≤ H) :
    Rails H S L R d x y where
  path := M.path
  left := M.left.trans sub
  right := M.right.trans sub
  dis := M.dis
  first := M.first
  last := M.last
  line i hi :=
    let h := M.line i hi
    ⟨h.first,h.last,h.chain.imp (fun _ _ e => edge e),h.nd⟩
  sub i hi := (M.sub i hi).trans sub
  apart := M.apart

variable {M : Rails G A L R d x y} {W : M.Window k}

def Rails.Window.lift (W : M.Window k) (sub : A ⊆ S) (edge : G ≤ H) :
    (M.lift sub edge).Window k where
  count := W.count
  block := W.block
  start := W.start
  stop := W.stop
  mid := W.mid
  ne := W.ne
  portion := W.portion
  first := W.first
  last := W.last
  path r hr i :=
    let h := W.path r hr i
    ⟨h.first,h.last,h.chain.imp (fun _ _ e => edge e),h.nd⟩
  interior r hr i := fun _ m =>
    ⟨sub (W.interior r hr i m).1,(W.interior r hr i m).2⟩
  clear := W.clear
  disjoint := W.disjoint

theorem Guard.lift (h : Guard W X Y) (sub : A ⊆ S) (edge : G ≤ H) :
    Guard (W.lift sub edge) X Y := by
  obtain ⟨E,u,v,f,l,t⟩ := h.bridge
  exact ⟨h.later,h.radial,h.first,E,fun _ m => ⟨sub (u m).1,(u m).2⟩,
    v.mono fun _ _ e => edge e,f,l,t⟩

theorem tile_vertex (inside : nodes P ⊆ S) {u v : V} (e : (tile G S P).Adj u v) :
    u ∈ S :=
  e.elim (fun h => h.2.1) (fun h => inside h.2.left)

/-- On sites away from the shared radial cuts every old edge
belongs to the retained sector. The completed boundary is also
kept, even at sites outside the smaller preliminary support. -/
theorem local_tile (other : nodes Q ⊆ T) (cover : G ≤ tile H S P ⊔ tile J T Q) :
    tile G (S \ T) P ≤ tile H S P := by
  intro u v e
  rcases e with h|h
  · exact (show (tile H S P).Adj u v ∨ (tile J T Q).Adj u v from cover h.1).resolve_right
      fun z => h.2.1.2 (tile_vertex other z)
  exact .inr h

/-- A connected old column that misses both cutting paths is
entirely in the sector containing its initial site. -/
theorem local_subset (inside : nodes P ⊆ S) (other : nodes Q ⊆ T)
    (cover : G ≤ tile H S P ⊔ tile J T Q)
    (conn : (G.induce A).Connected) (miss : Disjoint A (S ∩ T))
    (start : (A ∩ S).Nonempty) : A ⊆ S \ T := by
  obtain ⟨u,m,t⟩ := start
  intro v h
  refine propagate (P := fun z => z ∈ S \ T) conn m
    ⟨t,fun n => Set.disjoint_left.mp miss m ⟨t,n⟩⟩ ?_ h
  intro x _ y hy e w
  have p : (tile H S P).Adj x y :=
    (show (tile H S P).Adj x y ∨ (tile J T Q).Adj x y from cover e).resolve_right
      fun z => w.2 (tile_vertex other z)
  have s := tile_vertex inside p.symm
  exact ⟨s,fun t => Set.disjoint_left.mp miss hy ⟨s,t⟩⟩

#print axioms Rails.lift
#print axioms Rails.Window.lift
#print axioms Guard.lift
#print axioms tile_vertex
#print axioms local_tile
#print axioms local_subset

end GNRS.Tiles
