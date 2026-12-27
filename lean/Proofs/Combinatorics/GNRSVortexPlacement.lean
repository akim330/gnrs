import Proofs.Combinatorics.GNRSVortexCore

/-!
# Positions of surviving spokes

At a perimeter vertex whose spoke is outside the retained graph,
the flags at its pole end form one matching pair. Distinct surviving
indices therefore have distinct slots, and each corner connecting two
surviving indices gives a new perimeter edge.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Sum

variable {V P I : Type*} {F G : SimpleGraph V} {Y T : Set V} {π : T → P}
  (D : FlagMap (auxiliary F Y T π) I) {flag : T → I}

namespace FlagMap

variable [Finite I] {R : Set (Sym2 (Y ⊕ P))} {o : I} {inside : T ⊆ Y}
  (base : ∀ t, D.tail (D.a (flag t)) = inl (⟨t, inside t.property⟩ : Y))

include base in
/-- Slots of distinct surviving indices cannot agree, since the
two flags of one omitted spoke have the same opposite endpoint. -/
lemma separate {s t : T}
    (hs : D.place R (flag s) = D.place R o) (ht : D.place R (flag t) = D.place R o)
    (et : D.edge (flag t) ∉ R)
    (eq : D.slot R o (flag s) = D.slot R o (flag t)) : s = t := by
  have h : D.tail (D.a (flag s)) = D.tail (D.a (flag t)) := by
    rcases (D.slot_eq hs ht).mp eq with e | e
    · rw [e]
    · rw [e, D.mate_out et, D.ab, D.tail_b]
  rw [base, base] at h
  exact Subtype.ext (congrArg (fun v : Y => v.val) (inl.inj h))

end FlagMap

namespace Forest

variable [Fintype V] [Finite P] {l : V → V → ℝ} (A : Forest G F Y T l)
  {B : SimpleGraph (Y ⊕ P)} {J : Set (Sym2 (Y ⊕ P))} {o : I}

local notation "U" => A.keep π B J
local notation "R" => A.gamma π B J

variable (pole : ∀ t, D.tail (flag t) = inr (π t))
  (base : ∀ t, D.tail (D.a (flag t)) = inl (⟨t, A.inside t.property⟩ : Y))
  (ho : (A.poles π).graph ≤ B)
  (hj : J ⊆ (auxiliary F Y T π).edgeSet \ B.edgeSet)
  (hub : ∀ i, D.tail i ∈ A.retained (P := P) (A.keep π B J) →
    D.place (A.gamma π B J) i = D.place (A.gamma π B J) o)

include pole hub in
lemma spoke_hub (t : T) : D.place R (flag t) = D.place R o := by
  exact hub (flag t) (by rw [pole]; exact A.retained_pole _ _)

include pole base ho hj in
/-- The selected tips are exactly the indices for which the spoke
is a Γ-edge. -/
theorem spoke_mem (t : T) : D.edge (flag t) ∈ R ↔ t ∈ A.tips U := by
  rw [FlagMap.edge, pole, base, A.mem_gamma π B J ho hj, A.mem_tips]
  refine ⟨fun h => h.2.1, fun h => ⟨A.retained_pole _ _, h, .inl (ho ?_)⟩⟩
  exact ((A.spoke_adj π ⟨t, A.inside t.property⟩ (π t)).mpr ⟨t.property, rfl⟩).symm

variable [Finite I]

include pole base ho hj hub

theorem slot_inj (t : T) (_ : t ∉ A.tips U) (u : T) (hu : u ∉ A.tips U)
    (eq : D.slot R o (flag t) = D.slot R o (flag u)) : t = u :=
  D.separate (inside := A.inside) base
    (A.spoke_hub D pole hub t) (A.spoke_hub D pole hub u)
    (fun h => hu ((A.spoke_mem D pole base ho hj u).mp h)) eq

theorem carry (t : T) (ht : t ∉ A.tips U) (u : T) (hu : u ∉ A.tips U)
    (e : (D.old flag).Adj t u) :
    (Polygon.rim (D.span R o)).Adj (D.slot R o (flag t)) (D.slot R o (flag u)) :=
  D.corner_keep (A.spoke_hub D pole hub t) (A.spoke_hub D pole hub u)
    (fun h => ht ((A.spoke_mem D pole base ho hj t).mp h))
    (fun h => hu ((A.spoke_mem D pole base ho hj u).mp h)) e.2
    (fun eq => e.ne (A.slot_inj D pole base ho hj hub t ht u hu eq))

#print axioms FlagMap.separate
#print axioms spoke_hub
#print axioms spoke_mem
#print axioms slot_inj
#print axioms carry

end Forest
end GNRS.Vortex
