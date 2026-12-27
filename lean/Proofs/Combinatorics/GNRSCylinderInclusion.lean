import Proofs.Combinatorics.GNRSCylinderMatching

/-!
# Compatibility of two cuts of the compressed disk

The later core is strictly inside the earlier core. This is
a statement about every label, including vertices outside the
grid. For any exception the two signs would persist along a path
to the old perimeter, where they are impossible.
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

variable {O : List V} (l : Halo G Z K R D₀ O) (h : Halo G Z K R D₀ L)

lemma closed_end (a : x ∈ h.core) (off : x ∉ L) (e : P.Adj x y) :
    h.closed.Adj x y :=
  ⟨e,(h.index.away off y).trans (a.2.resolve_left off)⟩

lemma core_step (a : x ∈ h.core) (off : x ∉ L) (e : P.Adj x y) : y ∈ h.core :=
  h.assigned (h.closed_end a off e).symm

lemma nested (out : Disjoint (nodes O) h.core) (ins : nodes L ⊆ l.core) :
    h.core ⊆ l.core \ nodes O := by
  intro x m
  refine ⟨?_,fun u => Set.disjoint_left.mp out u m⟩
  by_contra missing
  obtain ⟨y,hy,A,_,c,hx,m'⟩ := h.flat.reach x m.1
  have bad : y ∈ h.core \ l.core := by
    apply propagate (P := fun v => v ∈ h.core \ l.core) c hx ⟨m,missing⟩ _ m'
    intro u _ v _ e old
    have hv := h.core_step old.1 (fun j => old.2 (ins j)) e
    exact ⟨hv,fun k => old.2
      (l.core_step k (fun z => Set.disjoint_left.mp out z hv) e.symm)⟩
  exact (h.near bad.1).2 hy

/-- The set of all vertices available to the society at this cut. -/
def society := exterior h.core L.get

lemma society_iff : x ∈ h.society ↔ x ∉ h.core ∨ x ∈ L :=
  or_congr Iff.rfl List.mem_iff_get.symm

lemma in_society (m : x ∈ L) : x ∈ h.society := h.society_iff.mpr (.inr m)

lemma before (e : h.rest.Adj x y) : x ∈ h.society := h.on_rest e

lemma outside_edge (hx : x ∉ h.core) (e : G.Adj x y) (ax : x ∉ Z) (ay : y ∉ Z) :
    h.rest.Adj x y := ⟨⟨e,fun m => hx m.2.1⟩,ax,ay⟩

lemma includes (nest : h.core ⊆ l.core \ nodes O) : l.rest ≤ h.rest := by
  intro x y e
  have m := l.society_iff.mp (l.before e)
  have off : x ∉ h.core :=
    fun q => m.elim (fun a => a (nest q).1) (fun a => (nest q).2 a)
  exact h.outside_edge off e.1.1 e.2.1 e.2.2

/-- Admit all later edges except for those between two society
vertices that were assigned to the disk. In particular, genuine
chords of O on the disk side cannot create spurious crossings. -/
def envelope (h : Halo G Z K R D₀ L) (l : Halo G Z K R D₀ O) :=
  l.rest ⊔ (h.rest \ Steiner.internal h.rest l.society)

lemma admitted : l.rest ≤ h.envelope l := le_sup_left

lemma local_edge (e : (h.envelope l).Adj x y) (u : x ∈ l.society) (v : y ∈ l.society) :
    l.rest.Adj x y := e.resolve_right fun w => w.2 ⟨w.1,u,v⟩

lemma open_edge (e : h.rest.Adj x y) (m : x ∉ l.society) :
    (h.envelope l).Adj x y := .inr ⟨e,fun p => m p.2.1⟩

lemma le (nest : h.core ⊆ l.core \ nodes O) : h.envelope l ≤ h.rest :=
  sup_le (includes l h nest) (fun _ _ e => e.1)

end Halo

namespace Oriented

variable {U : Channel P n d} {b q : ℕ}
  {h : Halo G Z K R D₀ (U.wheel b).rim}
  {l : Halo G Z K R D₀ (U.wheel a).rim}
  (u : Nest G Z K R D₀ U) (o : Oriented U b h) (v : Oriented U a l)

include u o v
theorem strict (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) :
    h.core ⊆ l.core \ nodes (U.wheel a).rim :=
  l.nested h (Set.disjoint_left.mpr fun _ m => h.free (o.before a ab) m)
    (v.behind u ha ab.le bd)

lemma envelope_sub (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) :
    h.envelope l ≤ h.rest := l.le h (o.strict u v ha ab bd)

lemma earlier (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) :
    l.society ⊆ h.coreᶜ := by
  intro x hx inside
  have m := o.strict u v ha ab bd inside
  exact (l.society_iff.mp hx).elim (fun a => a m.1) m.2

#print axioms strict
#print axioms envelope_sub
#print axioms earlier

end Oriented
#print axioms Halo.closed_end
#print axioms Halo.core_step
#print axioms Halo.nested
#print axioms Halo.society
#print axioms Halo.society_iff
#print axioms Halo.in_society
#print axioms Halo.before
#print axioms Halo.outside_edge
#print axioms Halo.includes
#print axioms Halo.envelope
#print axioms Halo.admitted
#print axioms Halo.local_edge
#print axioms Halo.open_edge
#print axioms Halo.le
end GNRS.Flat
