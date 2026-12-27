import Proofs.Combinatorics.GNRSVortexCutSphere

/-!
# Lifting connected regions of the surviving base

Every connected region of the surviving base containing a perimeter
vertex consists entirely of ordinary vertices. Lift such a region
to the auxiliary graph. Its image is connected, avoids the retained
vertices and respects disjointness from a second lifted region.
-/

noncomputable section
namespace GNRS.Vortex.Survives
open SimpleGraph Sum Steiner Problem

variable {V P : Type*} {F G : SimpleGraph V} {Y T Z : Set V} {π : T → P}
  {M N : Set ↥(Zᶜ)}

/-- Include the ordinary part of a set of surviving vertices into
the auxiliary vertex type. -/
def lifted (Y : Set V) (M : Set ↥(Zᶜ)) : Set (Y ⊕ P) :=
  {u | ∃ x : M, ∃ hx : x.val.val ∈ Y, u = inl (⟨x.val.val, hx⟩ : Y)}

lemma lifted_mem {x : ↥(Zᶜ)} (hx : x ∈ M) (hy : x.val ∈ Y) :
    inl (⟨x.val, hy⟩ : Y) ∈ lifted (P := P) Y M := ⟨⟨x, hx⟩, hy, rfl⟩

/-- At a vertex different from the known ordinary vertex, take the
first edge of any connecting walk. -/
lemma all_base (hc : (((internal F Y).induce Zᶜ).induce M).Connected)
    {x : ↥(Zᶜ)} (hx : x ∈ M) (hy : x.val ∈ Y) (v : M) : v.val.val ∈ Y := by
  by_cases he : v = ⟨x, hx⟩
  · exact he.symm ▸ hy
  obtain ⟨u, e⟩ := (hc v ⟨x, hx⟩).nonempty_neighborSet_left he
  exact e.2.1

/-- Connected sets at the positions of genuine perimeter vertices
lift to connected sets in the auxiliary graph. -/
lemma connected (hc : (((internal F Y).induce Zᶜ).induce M).Connected)
    {x : ↥(Zᶜ)} (hx : x ∈ M) (hy : x.val ∈ Y) :
    ((auxiliary F Y T π).induce (lifted Y M)).Connected := by
  let f (v : M) : Y ⊕ P := inl ⟨v.val.val, all_base hc hx hy v⟩
  have eq : lifted Y M = Set.range f := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact lifted_mem x.property (all_base hc hx hy x)
  rw [eq]
  exact connected_range hc f (fun _ _ e _ => e.1)

lemma separate (Y : Set V) (h : Disjoint M N) :
    Disjoint (lifted (P := P) Y M) (lifted Y N) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, he⟩
  have eq : x.val = y.val := Subtype.ext (congrArg (fun z : Y => z.val) (inl.inj he))
  exact Set.disjoint_left.mp h x.property (eq.symm ▸ y.property)

/-- The lift contains no pole, and an ordinary vertex in it was not
deleted on any of the selected paths. -/
lemma avoids [Fintype V] {l : V → V → ℝ} (A : Forest G F Y T l) (S : Finset Y)
    (M : Set ↥((A.cut S)ᶜ)) :
    Disjoint (A.retained (P := P) S) (lifted Y M) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨x, _, rfl⟩
  exact x.val.property h

#print axioms lifted_mem
#print axioms all_base
#print axioms connected
#print axioms separate
#print axioms avoids

end GNRS.Vortex.Survives
