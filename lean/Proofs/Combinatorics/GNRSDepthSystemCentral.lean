import Proofs.Combinatorics.GNRSDepthCellHoles

/-!
# Reducing all the open cells with a single pullback

The ambient graph for the reduced system contains only the known
surface edges and the compressed cell edges, plus all edges at
the apices. Vertices outside that system are isolated. Thus the
reduced system has no residual attachments to account for.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Structure Set

variable {V : Type*} {G H F : SimpleGraph V} {U S Z B C D T : Set V}
  {a g p k q n : ℕ} {x y : V}

namespace Surface

variable {d m : ℕ} {L : Fin q → List V} {A : Surface S (Set.range L) d}
  {cell K : Fin q → Set V} {E : Fin q → SimpleGraph V} {i j : Fin q}

namespace System
variable (h : System G Z A cell E) (t : Trimming L cell E K)

local notation "R" => unionCells S K
local notation "H₀" => combined A K (reduced cell K E)

local notation "H₁" => Steiner.internal (Structure.fill H₀ Z) (Max.max R Z)

include h t

lemma compression [Finite V] (apex : Z.ncard ≤ a) :
    Compression G H₁ (R ∪ Z) (a + 3) := by
  constructor
  · intro x y hx hy e
    refine ⟨⟨e.ne,?_⟩,hx,hy⟩
    by_cases z : x ∈ Z ∨ y ∈ Z
    · exact .inr z
    obtain ⟨l,r⟩ := not_or.mp z
    exact .inl (h.live_edges t ⟨hx.resolve_right l,l⟩ ⟨hy.resolve_right r,r⟩ e)
  intro C dis conn
  obtain ⟨cl,sz⟩ := h.deleted t dis conn
  have sub : Structure.rim G (R ∪ Z) C ⊆ Structure.rim G R C \ Z ∪ Z := by
    intro x hx
    by_cases m : x ∈ Z
    · exact .inr m
    exact .inl ⟨⟨hx.1.resolve_right m,hx.2⟩,m⟩
  refine ⟨fun _ hx _ hy ne => ⟨fill_clique cl sub hx hy ne,hx.1,hy.1⟩,
    (ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans ?_)⟩
  omega

lemma trimmed : System H₁ Z A K (reduced cell K E) := by
  refine ⟨fun i j ne => (h.apart i j ne).mono (t.sub i) (t.sub j),
    h.overlap t,h.orders,?_,?_⟩
  · intro x hx y hy e
    exact e.1.2.resolve_right (not_or.mpr ⟨hx.2,hy.2⟩)
  intro C f
  have empty : Structure.rim H₁ R C \ Z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨_,y,c,e⟩,_⟩
    exact (f.sub c).2 e.2.2
  dsimp only
  rw [empty]
  exact ⟨empty_subset _,by simp,fun _ m => m.elim⟩

end System
namespace System
variable {B₀ : Surface S (Set.range L) (g+q)} (h : System G Z B₀ cell E)
include h

/-- No large crooked transaction in any cell suffices, with
uniform constants independent of the number of vertices. -/
theorem central [Finite V] (apex : Z.ncard ≤ a) (poles : q ≤ max 1 p) (genus : g ≤ m)
    (hk : 4 ≤ k) (absent : ∀ i, ¬ Ear.Crooked (E i) (cell i) (L i).get k) :
    Central G (S ∪ Z) a m p (8*k+10) := by
  choose K keep sub small parts using fun i =>
    Ear.rendition (h.orders.nd i) (h.orders.long i) (h.inside i) hk (absent i)
  have t : Trimming L cell E K := ⟨keep,sub,small⟩
  apply (h.compression t apex).restore (union_subset_union subset_union_left Subset.rfl)
    (Nat.add_le_add_left (le_max_left ..) _)
  obtain ⟨B,F,ret,ad,edges,joins⟩ :=
    ((h.trimmed t).renditions parts).center apex poles genus
  exact ⟨B,F,ret,ad,edges,fun C f => ⟨(joins C f).1,(joins C f).2.1⟩⟩


#print axioms compression
#print axioms trimmed
#print axioms central

end System
end Surface
end GNRS.Depth
