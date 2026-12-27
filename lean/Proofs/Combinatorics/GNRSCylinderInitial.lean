import Proofs.Combinatorics.GNRSCylinderInterval
import Proofs.Combinatorics.GNRSTilesActiveSlide

/-!
# Starting the recursion at an interior circuit

Keep the disk on the deeper side. Its complementary society
includes an annulus with a full channel and the last path out
to the disk boundary. The apex set is the original one.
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

include u o v conn in
theorem active (ha : 1 ≤ a) (eq : b = a + (q+1)) (bd : b ≤ d) :
    Nonempty (Tiles.Active h.rest h.society Z (U.wheel b).rim n q) := by
  subst b
  have ab : a < a + (q+1) := by omega
  obtain ⟨ring,robust⟩ := o.ring u v conn ha ab bd
  have e := o.annulus_available u v conn ha ab bd
  have sub := o.band_zone u v conn ha ab bd
  rw [Nat.add_sub_cancel_left] at e sub
  refine ⟨⟨_,_,_,_,ring,robust,e.crossing sub,?_,
    l.annulus_actual conn h ring.separate.apart,
    o.annulus_casing u v conn ha ab bd⟩⟩
  rw [l.zone_eq conn h]
  exact inter_subset_right

#print axioms active

end Oriented

namespace Halo
open Surface
variable (h : Halo G Z K R D₀ L) (conn : Tiles.Biconnected P K)

/-- Every vertex is represented at this first step. -/
lemma total : unionCells h.core (fun _ : Fin 1 => h.society) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact or_iff_not_imp_left.mpr fun e => ⟨0,h.society_iff.mpr (.inl e)⟩

include conn in
theorem initial :
    ∃ A : Surface h.core (range fun _ : Fin 1 => L) (0+1),
      System G Z A (fun _ => h.society) (fun _ => h.rest) ∧
      Faithful G Z (fun _ : Fin 1 => h.society) (fun _ => h.rest) ∧
      Column.Supported G (unionCells h.core (fun _ : Fin 1 => h.society) ∪ Z) := by
  obtain ⟨A,ident⟩ : ∃ A : Surface h.core (range fun _ : Fin 1 => L) (0+1),
      ∀ x y, A.Edge x y ↔ (h.sheet conn).graph.Adj x y := by
    rw [Set.range_const]
    exact (h.tile_disk conn).1.model
  refine ⟨A,⟨fun i j m => (m (Subsingleton.elim _ _)).elim,?_,?_,?_,?_⟩,
    fun _ _ _ _ _ e => ⟨e.1.1,e.2⟩,?_⟩
  · intro i
    ext x
    exact ⟨fun m => (h.society_iff.mp m.2).resolve_left (not_not.mpr m.1),
      fun m => ⟨h.rim m,h.in_society m⟩⟩
  · exact ⟨fun _ => h.cycle.nd,fun _ => h.cycle.long,
      fun {_ _ _} _ _ => Subsingleton.elim _ _⟩
  · intro x hx y hy e
    by_cases c : h.closed.Adj x y
    · exact .inl ((ident _ _).mpr ((h.sheet_adj conn).mpr (.inl c)))
    have f : h.rest.Adj x y := ⟨⟨e,fun m => c m.1⟩,hx.2,hy.2⟩
    exact .inr ⟨0,h.before f,h.before f.symm,f⟩
  · intro C gap
    obtain ⟨x,m⟩ := Disc.inhabited gap.conn
    have bad := (gap.sub m).2
    exact (bad (.inl (h.total.superset (mem_univ x)))).elim
  rw [h.total,Set.univ_union]
  exact fun _ _ _ => mem_univ _

#print axioms total
#print axioms initial

end Halo
end GNRS.Flat
