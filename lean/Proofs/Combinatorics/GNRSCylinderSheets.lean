import Proofs.Combinatorics.GNRSRoundAligned
import Proofs.Combinatorics.GNRSCylinderHost
import Proofs.Combinatorics.GNRSTilesOutside

/-!
# Annuli on the actual wall and the exact graph of a disk

The core region of the signed cut agrees with its polygonal
side. The only difference in their edge conventions is that
the polygonal side also retains the rim edges themselves.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

namespace Halo
variable (h : Halo G Z K R D₀ L) (conn : Tiles.Biconnected P K)

def sheet : Sheet D₀ K L :=
  ⟨conn.1,h.cycle,fun _ p => (h.rim p).1,h.index,-h.sign,by have := h.unit; omega⟩

lemma sheet_core : (h.sheet conn).face = h.core := rfl

lemma sheet_adj : (h.sheet conn).graph.Adj x y ↔ h.closed.Adj x y ∨ Border L x y := by
  constructor
  · rintro ⟨e,b|s⟩
    · exact .inr b
    exact .inl ⟨e,s⟩
  rintro (e|b)
  · exact ⟨e.1,.inr e.2⟩
  exact (h.sheet conn).boundary b

lemma sheet_edge (e : (h.sheet conn).graph.Adj x y) : G.Adj x y := by
  rcases (h.sheet_adj conn).mp e with r|r
  · exact h.edge r
  exact h.flat.real (h.rim r.left).1 (h.near (h.rim r.left)).2 e.1

lemma supported : Tiles.tile (h.sheet conn).graph h.core L = (h.sheet conn).graph := by
  rw [← h.sheet_core conn,(h.sheet conn).tile]
  ext x y
  exact ⟨fun e => e.1,fun e => ⟨e,(h.sheet conn).interior (h.flat.ends e.1) e,
    (h.sheet conn).interior (h.flat.ends e.1.symm) e.symm⟩⟩

/-- All labels in this region are original vertices. No
further compression of this disk is needed. -/
theorem tile_disk :
    Tiles.Disk (h.sheet conn).graph h.core L ∧
      Tiles.Biconnected (h.sheet conn).graph h.core := by
  obtain ⟨F,p⟩ := (h.sheet conn).patch conn
  rw [h.sheet_core conn] at p
  have t : Tiles.Disk (Tiles.tile (h.sheet conn).graph h.core L) h.core L :=
    ⟨p.nd,p.long,Polygons.initial p,fun _ _ => Tiles.sides p⟩
  have s := Tiles.Biconnected.single p
  rw [h.supported conn] at t s
  exact ⟨t,s⟩

end Halo

namespace Oriented
open Channel
variable {U : Channel P n d} {b q : ℕ}
  {h : Halo G Z K R D₀ (U.wheel b).rim}
  (u : Nest G Z K R D₀ U) (o : Oriented U b h)
variable {l : Halo G Z K R D₀ (U.wheel a).rim}
  (v : Oriented U a l)
variable (conn : Tiles.Biconnected P K)

include u o v

lemma beyond (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) :
    nodes (U.wheel b).rim ⊆ l.core ∧ Disjoint (nodes (U.wheel a).rim) h.core :=
  ⟨v.behind u ha ab.le bd,Set.disjoint_left.mpr fun _ m => h.free (o.before a ab) m⟩

theorem ring (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) :
    Tiles.Ring ((l.sheet conn).strip (h.sheet conn)) ((l.sheet conn).zone (h.sheet conn))
      (U.wheel a).rim (U.wheel b).rim ∧
    Tiles.Biconnected ((l.sheet conn).strip (h.sheet conn)) ((l.sheet conn).zone (h.sheet conn)) :=
  (l.sheet conn).ring (h.sheet conn) conn (o.beyond u v ha ab bd).1 (o.beyond u v ha ab bd).2

lemma band_zone (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) :
    U.band a (b-a) ⊆ (l.sheet conn).zone (h.sheet conn) := by
  intro x m
  refine ⟨v.band_core u ha (by omega) m,?_⟩
  intro bad
  rcases m with ⟨r,_,hr,t⟩|⟨r,_,hr,j,t⟩
  · rcases (show r ≤ b by omega).eq_or_lt with rfl|rb
    · exact bad.2 t
    exact h.free (o.before r rb) t bad.1
  exact h.free (o.inward bd (by omega) j) t bad.1

#print axioms beyond
#print axioms ring
#print axioms band_zone

end Oriented
#print axioms Halo.sheet
#print axioms Halo.sheet_core
#print axioms Halo.sheet_adj
#print axioms Halo.sheet_edge
#print axioms Halo.supported
#print axioms Halo.tile_disk
end GNRS.Flat
