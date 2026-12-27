import Proofs.Combinatorics.GNRSStripLinked
import Proofs.Combinatorics.GNRSStripOutgoing

/-!
# Launching a linkage across the first row

The gate row a itself may have arbitrary additional contacts.
Every selected extension leaves it immediately at the outgoing
gate, and first meets the later band at the incoming gate on
row a+1. The extension uses only actual radial edges.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
    {Z K R J S D X Y : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y : V}


namespace Channel

variable (U : Channel P n d)

/-- The full radial segment from wheel a to wheel a+1. -/
def departure (a : ℕ) (i : Fin n) :=
  nodes (Depth.segment (U.start a i) (U.mid a i) (U.stop a i))

omit [Fintype V] in
lemma departure_in (ad : a < d) (i : Fin n) :
    U.departure a i ⊆ U.privatePath a (a+1) i := by
  intro z m
  simp only [departure,mem_nodes,Depth.segment,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false] at m
  rcases m with rfl|q|rfl
  · exact .inr ⟨a,le_rfl,by omega,.inl (U.first a ad i)⟩
  · exact .inr ⟨a,le_rfl,by omega,.inr q⟩
  exact .inl rfl

omit [Fintype V] in
lemma departure_band (ad : a < d) (i : Fin n) :
    U.departure a i ⊆ U.band a 1 := by
  rintro x m
  rcases U.departure_in ad i m with rfl|⟨s,h,t,p|p⟩
  · exact .inl ⟨a+1,by omega,le_rfl,(U.wheel _).sub i (U.last _ ad _)⟩
  · exact .inl ⟨s,h,t.le,(U.wheel _).sub i p⟩
  exact .inr ⟨s,h,t,i,p⟩

#print axioms departure
#print axioms departure_in
#print axioms departure_band
end Channel

namespace Oriented
variable {l : Halo G Z K R D₀ (U.wheel a).rim}
    (u : Nest G Z K R D₀ U) (v : Oriented U a l)
    {f : Fin k → Fin n}

include u v

lemma first_only (ha : 1 ≤ a) (ad : a < d) (i : Fin n)
    (m : x ∈ U.departure a i) (old : x ∈ l.society) : x = U.start a i := by
  simp only [Channel.departure,mem_nodes,Depth.segment,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false] at m
  rcases m with m|m|rfl
  · exact m
  · exact (Set.disjoint_left.mp (v.later_middle u ha le_rfl ad i) m old).elim
  exact (Set.disjoint_left.mp (v.later_row u ha (by omega : a < a+1) ad)
    ((U.wheel _).sub i (U.last _ ad _)) old).elim

lemma departs (ha : 1 ≤ a) (ad : a+1+r ≤ d) :
    Disjoint l.society (U.band (a+1) r) := by
  apply Set.disjoint_right.mpr
  rintro x (⟨t,l,h,m⟩|⟨t,l,h,j,m⟩)
  · exact Set.disjoint_left.mp (v.later_row u ha (by omega) (by omega)) m
  exact Set.disjoint_left.mp (v.later_middle u ha (by omega) (by omega) _) m

theorem launch (ha : 1 ≤ a) (ad : a+1+r ≤ d)
    (lines : ∀ i, Line H (U.start a i) (U.stop a i)
      (Depth.segment (U.start a i) (U.mid a i) (U.stop a i)))
    (sub : U.band a 1 ⊆ S) (early : D ⊆ l.society)
    (late : X ∩ U.band a 1 ⊆ U.band (a+1) r)
    (inj : Function.Injective f) :
    Channel.Launch H S D X (U.start a ∘ f) (U.stop a ∘ f) (U.departure a ∘ f) := by
  have h : a < d := by omega
  refine ⟨fun i => (U.departure_band h _).trans sub,fun i => (lines _).conn,
    fun _ => (lines _).start,fun _ => (lines _).finish,
    fun i x m e => v.first_only u ha h _ m (early e),?_,?_⟩
  · intro i x m e
    exact (U.departure_in h (f i) m).resolve_right fun p =>
      Set.disjoint_left.mp (U.column_before ad _) p (late ⟨e,U.departure_band h _ m⟩)
  intro i j ne
  exact (U.private_dis (by omega) h (inj.ne ne)).mono (U.departure_in h _) (U.departure_in h _)

#print axioms first_only
#print axioms departs
#print axioms launch
end Oriented
end GNRS.Flat
