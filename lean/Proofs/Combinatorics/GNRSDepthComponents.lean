import Proofs.Combinatorics.GNRSDepthTorso

/-!
# The exact attachments of omitted components

Each connected component outside the ordered torso lies behind
one small bag. Take the set of all its neighbors on the retained
side. Any two such neighbors can be joined by an edge in the
completed torso without violating edge coverage.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


namespace Torso
variable (U : Torso G rim k) {x y : V} {i j b : Fin n}


theorem retained (i : Fin n) : rim i ∈ U.T := U.sub i (U.site i)

variable (Z : (G.induce U.Tᶜ).ConnectedComponent)

/-- Vertex set of an omitted component in the original vertex type. -/
def interior : Set V := Subtype.val '' Z.supp

/-- Its actual neighborhood in the retained part. -/
def boundary : Set V := {y | y ∈ U.T ∧ ∃ x ∈ U.interior Z, G.Adj x y}

theorem omitted (h : x ∈ U.interior Z) : x ∉ U.T := by
  obtain ⟨u,_,rfl⟩ := h
  exact u.property

theorem neighbor_mem (h : x ∈ U.interior Z) (e : G.Adj x y) (hy : y ∉ U.T) :
    y ∈ U.interior Z := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨⟨y,hy⟩,Z.mem_supp_of_adj_mem_supp hu e,rfl⟩

theorem slot_eq {u v : ↥(U.Tᶜ)} (path : (G.induce U.Tᶜ).Reachable u v) :
    U.slot u = U.slot v := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => rfl
  | @cons u v w e p ih => exact (U.same u.property v.property e).trans ih

/-- A single index works for every edge leaving this component. -/
theorem component :
    ∃ i, (∀ x ∈ U.interior Z, U.slot x = i) ∧ U.boundary Z ⊆ U.bag i := by
  obtain ⟨v,hv⟩ := Z.nonempty_supp
  have common (x : V) (hx : x ∈ U.interior Z) : U.slot x = U.slot v := by
    obtain ⟨u,hu,rfl⟩ := hx
    exact U.slot_eq (Z.reachable_of_mem_supp hu hv)
  refine ⟨U.slot v,common,?_⟩
  rintro y ⟨hy,x,hx,e⟩
  rw [← common x hx]
  exact U.attach (U.omitted Z hx) hy e

theorem boundary_small [Finite V] : (U.boundary Z).ncard ≤ 2 * (k-1) + 1 := by
  obtain ⟨i,_,sub⟩ := U.component Z
  exact (Set.ncard_le_ncard sub).trans (U.small i)

theorem separates :
    Separation G (U.interior Z ∪ U.boundary Z) (U.interior Z)ᶜ ∧
    (U.interior Z ∪ U.boundary Z) ∩ (U.interior Z)ᶜ = U.boundary Z := by
  constructor
  · constructor
    · apply Set.eq_univ_of_forall
      intro x
      by_cases hx : x ∈ U.interior Z
      · exact .inl (.inl hx)
      · exact .inr hx
    rintro x ⟨_,hx⟩ y ⟨out,hy⟩ e
    have hx' : x ∈ U.interior Z := not_not.mp hx
    by_cases hit : y ∈ U.T
    · exact hy (.inr ⟨hit,x,hx',e⟩)
    exact out (U.neighbor_mem Z hx' e hit)
  · ext x
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨.inr h,fun hx => U.omitted Z hx h.1⟩⟩

/-- Completing the attachment to a clique only introduces edges
already covered by the ordered bags. -/
theorem completion (h : G.Adj x y ∨ ∃ C, x ∈ U.boundary C ∧ y ∈ U.boundary C)
    (hx : x ∈ U.T) (hy : y ∈ U.T) : ∃ i, x ∈ U.bag i ∧ y ∈ U.bag i := by
  rcases h with e | ⟨W,hx',hy'⟩
  · exact U.edge hx hy e
  obtain ⟨i,_,sub⟩ := U.component W
  exact ⟨i,sub hx',sub hy'⟩

#print axioms retained
#print axioms interior
#print axioms boundary
#print axioms omitted
#print axioms neighbor_mem
#print axioms slot_eq
#print axioms component
#print axioms boundary_small
#print axioms separates
#print axioms completion

end Torso
end GNRS.Depth
