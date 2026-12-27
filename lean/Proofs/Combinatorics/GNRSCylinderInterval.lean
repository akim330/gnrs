import Proofs.Combinatorics.GNRSCylinderIntersection

/-!
# Preserving the whole channel between two interior levels

The closed annulus is a planar part of the exterior graph. The
channel uses actual edges on both boundary circuits and in every
block along the radial paths.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

namespace Oriented
open Channel
variable {U : Channel P n d} {b q : ℕ}
  {h : Halo G Z K R D₀ (U.wheel b).rim}
  (u : Nest G Z K R D₀ U) (o : Oriented U b h)
variable {l : Halo G Z K R D₀ (U.wheel a).rim}
  (v : Oriented U a l)
variable (conn : Tiles.Biconnected P K)

include u o v

lemma annulus_casing (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) :
    Casing (Steiner.internal h.rest h.society)
      ((l.sheet conn).strip (h.sheet conn)) Z ((l.sheet conn).zone (h.sheet conn))
      (nodes (U.wheel a).rim) := by
  obtain ⟨ring,t⟩ := o.ring u v conn ha ab bd
  have real := l.annulus_actual conn h ring.separate.apart
  have start {x} (m : x ∈ (l.sheet conn).zone (h.sheet conn)) : x ∈ l.core := m.1
  refine ⟨l.flat.clean.mono_left (fun _ m => (start m).1),ring.inside,?_,
    ring.circuit.connected,?_,fun _ _ _ _ e => real e,?_⟩
  · intro x m
    obtain ⟨y,n⟩ := Disc.inhabited ring.circuit.connected
    exact ⟨y,n,Via.along t.1 Subset.rfl m (ring.inside n)⟩
  · intro x y e
    obtain ⟨A,w⟩ := ring.model
    exact A.first ((w _ _).mpr e)
  intro x y m off nz e
  have p := l.near (start m)
  have edge := l.flat.full p.1 p.2 nz e.1.1.1
  exact (l.annulus_edge conn h ring.separate.apart).mpr
    ⟨(l.sheet_adj conn).mpr (.inl (l.closed_end (start m) off edge)),e.1⟩

lemma annulus_available (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) :
    U.Available ((l.sheet conn).strip (h.sheet conn)) a (b-a) := by
  have ring := (o.ring u v conn ha ab bd).1
  have w := o.band_zone u v conn ha ab bd
  have lift {x y} (m : x ∈ U.band a (b-a)) (outside : x ∉ l.society)
      (e : P.Adj x y) (e' : (h.envelope l).Adj x y) :
      ((l.sheet conn).strip (h.sheet conn)).Adj x y := by
    have f := l.closed_end (w m).1 (fun r => outside (l.in_society r)) e
    exact (l.annulus_edge conn h ring.separate.apart).mpr
      ⟨(l.sheet_adj conn).mpr (.inl f),o.envelope_sub u v ha ab bd e'⟩
  refine ⟨by omega,?_,?_⟩
  · intro r l' h'
    by_cases e : r = a
    · subst r
      exact ring.circuit
    by_cases k : r = b
    · subst r
      exact ring.swap.circuit
    have c := (U.wheel r).circuit
    refine ⟨c.nd,c.long,?_⟩
    intro x y p
    exact lift (.inl ⟨r,l',h',p.left⟩)
      (Set.disjoint_left.mp (v.later_row u ha (by omega) (by omega)) p.left)
      (c.edge p) ((o.wheel_graph u v ha ab bd (by omega) (by omega)).edge p)
  intro r l' h' i
  have p := U.path r (by omega) i
  have edge := o.path_graph u v ha ab bd (show 1 ≤ r by omega) (by omega) i
  let L := Depth.segment (U.start r i) (U.mid r i) (U.stop r i)
  have loc (t) (m : t ∈ L) (ne : t ≠ U.start r i) :
      t ∈ U.band a (b-a) ∧ t ∉ l.society := by
    simp only [L,Depth.segment,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
    rcases m.resolve_left ne with mid|rfl
    · exact ⟨.inr ⟨r,l',h',i,mid⟩,
        Set.disjoint_left.mp (v.later_middle u ha l' (by omega) i) mid⟩
    have endpt := (U.wheel _).sub i (U.last r (by omega) i)
    exact ⟨.inl ⟨r+1,by omega,h',endpt⟩,
      Set.disjoint_left.mp (v.later_row u ha (by omega) (by omega)) endpt⟩
  refine ⟨p.first,p.last,?_,p.nd⟩
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro x y A B eq
  have g : Step L x y := ⟨A,B,eq⟩
  have t := g.rel p.chain
  have z := g.rel edge.chain
  by_cases x0 : x = U.start r i
  · have j := loc y g.right (fun y0 => t.ne (x0.trans y0.symm))
    exact (lift j.1 j.2 t.symm z.symm).symm
  exact lift (loc x g.left x0).1 (loc x g.left x0).2 t z

#print axioms annulus_casing
#print axioms annulus_available

end Oriented
end GNRS.Flat
