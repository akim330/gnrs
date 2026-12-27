import Proofs.Combinatorics.GNRSCylinderAmbient
import Proofs.Combinatorics.GNRSRoundBand

/-!
# Cutting along an interior circuit

The disk side of the new circuit is a genuine disk in the
compressed graph. Its own cyclic edges are left to the other
side so that every radial path can still be used. An arbitrary
graph may be attached beyond the old perimeter.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

/-- The sign is oriented toward the old perimeter. -/
structure Halo (G : SimpleGraph V) (Z K R : Set V) (D₀ : Column.Rotation P) (L : List V) where
  flat : Casing G P Z K R
  cycle : Circuit P L
  index : Indexing D₀ L
  sign : ℤ
  unit : sign = 1 ∨ sign = -1
  shore : Drum.AtSide index R sign

namespace Halo

variable (h : Halo G Z K R D₀ L)

lemma nz : h.sign ≠ 0 := by have := h.unit; omega

/-- Every vertex off the circuit in K has one of the two signs.
Use access to R to rule out floating components of arbitrary height. -/
lemma either (hx : x ∈ K) (off : x ∉ L) :
    h.index.height x = h.sign ∨ h.index.height x = -h.sign := by
  obtain ⟨t,ht,A,_,c,hx',ht'⟩ := h.flat.reach x hx
  apply Disc.propagate (P := fun y => y ∉ L →
    h.index.height y = h.sign ∨ h.index.height y = -h.sign)
    c ht' (fun _ => .inl (h.shore _ ht).2) _ hx' off
  intro u _ v _ e ih m
  rw [h.index.contact e m]
  by_cases hu : u ∈ L
  · have := h.index.regular h.cycle hu e (fun p => m p.right)
    have := h.unit
    omega
  rw [h.index.away hu]
  exact ih hu

/-- Keep both the new rim and the region of opposite sign. -/
def core := {x | x ∈ K ∧ (x ∈ L ∨ h.index.height x = -h.sign)}

/-- The region beyond the old perimeter where nonplanar edges
are allowed, including the perimeter itself. -/
def far (K R : Set V) := (K \ R)ᶜ

/-- Only edges strictly on the disk side. -/
def closed : SimpleGraph V where
  Adj x y := P.Adj x y ∧ h.index.color x y = -h.sign
  symm := ⟨fun _ _ e => ⟨e.1.symm,(h.index.symm e.1.symm).trans e.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The remaining society, with all new perimeter edges. -/
def rest := outside G Z h.core h.closed

lemma rim (m : x ∈ L) : x ∈ h.core := by
  obtain ⟨_,_,_,e⟩ := h.cycle.adjacent m
  exact ⟨h.flat.ends (h.cycle.edge e),.inl m⟩

lemma near (m : x ∈ h.core) : x ∈ K \ R := by
  refine ⟨m.1,fun hr => ?_⟩
  have a := h.shore _ hr
  have b := m.2.resolve_left a.1
  have := h.nz
  omega

lemma assigned (e : h.closed.Adj x y) : x ∈ h.core := by
  refine ⟨h.flat.ends e.1,or_iff_not_imp_left.mpr fun m => ?_⟩
  exact (h.index.away m y).symm.trans e.2

lemma edge (e : h.closed.Adj x y) : G.Adj x y :=
  h.flat.real (h.assigned e).1 (h.near (h.assigned e)).2 e.1

/-- The old virtual perimeter lies entirely on the other side.
The whole new disk therefore uses only real edges. -/
theorem disk : Disk G Z h.core L.get h.closed := by
  refine ⟨fun _ _ e => h.cycle.nd.get_inj_iff.mp e,
    fun _ => h.rim (List.get_mem _ _),h.flat.clean.mono_left (fun _ m => m.1),
    fun _ _ => h.edge,?_,?_⟩
  · intro x hx off y hy e
    have m : x ∉ L := fun a => off (List.mem_iff_get.mp a)
    have q : h.closed.Adj x y :=
      ⟨h.flat.full hx.1 (h.near hx).2 hy e,(h.index.away m _).trans (hx.2.resolve_left m)⟩
    exact ⟨h.assigned q.symm,q⟩
  intro i j k l ij jk kl A B sa sb ca cb d ai ak bj bl
  have le : h.closed ≤ h.index.bank (-h.sign) := fun _ _ e => ⟨e.1,.inr e.2⟩
  exact h.index.no_cross h.cycle (neg_ne_zero.mpr h.nz) i j k l ij jk kl A B sa sb
    (ca.mono (fun _ _ e => le e)) (cb.mono (fun _ _ e => le e)) d ai ak bj bl

lemma rest_of_bank (hx : x ∈ K \ R) (e : (h.index.bank h.sign).Adj x y) :
    h.rest.Adj x y := by
  have ne : h.index.color x y ≠ -h.sign := by
    have := h.nz
    rcases e.2 with d|m
    · rw [h.index.border h.cycle d]
      omega
    omega
  exact ⟨⟨h.flat.real hx.1 hx.2 e.1,fun a => ne a.1.2⟩,
    Set.disjoint_left.mp h.flat.clean hx.1,Set.disjoint_left.mp h.flat.clean (h.flat.ends e.1.symm)⟩

lemma bank_of_rest (hx : x ∈ K \ R) (e : h.rest.Adj x y) :
    (h.index.bank h.sign).Adj x y := by
  have a := h.flat.full hx.1 hx.2 e.2.2 e.1.1
  have ne : h.index.color x y ≠ -h.sign := by
    intro m
    have q : h.closed.Adj x y := ⟨a,m⟩
    exact e.1.2 ⟨q,h.assigned q,h.assigned q.symm⟩
  refine ⟨a,or_iff_not_imp_left.mpr fun away => ?_⟩
  by_cases m : x ∈ L
  · have := h.index.regular h.cycle m a away
    have := h.unit
    omega
  rw [h.index.away m] at ne ⊢
  exact (h.either hx.1 m).resolve_right ne

/-- All paths from the new rim toward the nonplanar graph first
traverse the planar bank with the old perimeter as frontier. -/
theorem frontier : Frontier h.rest (h.index.bank h.sign) (far K R) R := by
  refine ⟨fun _ m d => d.2 m,h.shore.connected h.flat.outer,?_⟩
  intro x y hx e
  have q := h.bank_of_rest (not_not.mp hx) e
  exact ⟨q,fun m => by_contra fun off => m ⟨h.flat.ends q.1.symm,off⟩⟩

#print axioms nz
#print axioms either
#print axioms core
#print axioms far
#print axioms closed
#print axioms rest
#print axioms rim
#print axioms near
#print axioms assigned
#print axioms edge
#print axioms disk
#print axioms rest_of_bank
#print axioms bank_of_rest
#print axioms frontier

end Halo
#print axioms Halo
end GNRS.Flat
