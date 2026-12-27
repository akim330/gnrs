import Proofs.Combinatorics.GNRSVortexGamma
import Proofs.Combinatorics.GNRSVortexDisjoint
import Proofs.Combinatorics.GNRSVortexLiftRegion

/-!
# The clean order obstruction on the remaining perimeter

The order at the shared boundary component of Γ supplies the
combinatorial disc condition of `sub:cut` in
`Papers/gnrs-article.tex`. Two disjoint alternating connections
would lift to the auxiliary graph as two disjoint connected regions
off the hub. Their incident spokes contradict the planar
noncrossing theorem for the original boundary order.
-/

noncomputable section
namespace GNRS.Vortex.Forest
open SimpleGraph Sum Steiner

variable {V P I : Type*} [Fintype V] [Finite P] [Finite I]
  {G F : SimpleGraph V} {Y T : Set V} {l : V → V → ℝ} {π : T → P}
  (A : Forest G F Y T l) (D : FlagMap (auxiliary F Y T π) I)
  {flag : T → I} {B : SimpleGraph (Y ⊕ P)} {J : Set (Sym2 (Y ⊕ P))}
  {o : I} {L : List I}

local notation "U" => A.keep π B J
local notation "R" => A.gamma π B J
local notation "Z" => A.cut (A.keep π B J)
local notation "K" => A.retained (P := P) (A.keep π B J)

variable (pole : ∀ t, D.tail (flag t) = inr (π t))
  (base : ∀ t, D.tail (D.a (flag t)) = inl (⟨t, A.inside t.property⟩ : Y))
  (ho : (A.poles π).graph ≤ B) (hb : B ≤ auxiliary F Y T π) (ht : B.IsTree)
  (hj : J ⊆ (auxiliary F Y T π).edgeSet \ B.edgeSet)

include pole base ho hb ht hj

theorem clean_of_plane (plane : D.Plane R) (hub : ∀ i, D.place R i = D.place R o ↔ D.tail i ∈ K) :
    Clean ((internal F Y).induce Zᶜ) {x | x.val ∈ T} (D.postPos flag R o Z) := by
  intro a ha b hB c hc d hd ab bc cd M N cm cn dis am cm' bn dn
  change a.val ∈ T at ha
  change b.val ∈ T at hB
  change c.val ∈ T at hc
  change d.val ∈ T at hd
  rw [D.postPos_eq _ _ _ _ a ha, D.postPos_eq _ _ _ _ b hB] at ab
  rw [D.postPos_eq _ _ _ _ b hB, D.postPos_eq _ _ _ _ c hc] at bc
  rw [D.postPos_eq _ _ _ _ c hc, D.postPos_eq _ _ _ _ d hd] at cd
  have ends (i : I) (h : D.edge i ∈ R) : D.tail i ∈ K :=
    ((A.mem_gamma π B J ho hj _ _).mp h).1
  have atHub (t : T) : D.place R (flag t) = D.place R o := by
    rw [hub, pole]
    exact A.retained_pole _ _
  have tip {M : Set ↥(Zᶜ)} (x : ↥(Zᶜ)) (hx : x.val ∈ T) (hm : x ∈ M) :
      D.tail (D.a (flag ⟨x.val, hx⟩)) ∈ Survives.lifted Y M := by
    rw [base]
    exact Survives.lifted_mem hm _
  exact plane.no_cross (ht.connected.mono hb) ends (fun i => (hub i).mp)
    (atHub ⟨a.val, ha⟩) (atHub ⟨b.val, hB⟩) (atHub ⟨c.val, hc⟩) (atHub ⟨d.val, hd⟩)
    ab bc cd (Survives.connected cm am (A.inside ha)) (Survives.connected cn bn (A.inside hB))
    (Survives.avoids A U M) (Survives.avoids A U N) (Survives.separate Y dis)
    (tip a ha am) (tip c hc cm') (tip b hB bn) (tip d hd dn)

variable [Nonempty I]

/-- Choose the starting flag anywhere on Γ. The shared boundary
and the clean order now follow directly from the ordered cotree. -/
theorem gamma_clean (joins : D.Joins ∅ L)
    (eq : D.selected L = (auxiliary F Y T π).edgeSet \ (B.edgeSet ∪ J))
    (all : ∀ i j, D.dual (D.selected L) i j) (start : D.tail o ∈ K) :
    (∀ i, D.tail i ∈ K → D.place R i = D.place R o) ∧
    Clean ((internal F Y).induce Zᶜ) {x | x.val ∈ T} (D.postPos flag R o Z) := by
  have hub (i : I) : D.place R i = D.place R o ↔ D.tail i ∈ K := by
    rw [A.gamma_place D ho hb ht hj joins eq all]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ start) And.left, fun h => .inr ⟨h, start⟩⟩
  exact ⟨fun i => (hub i).mpr, A.clean_of_plane D pole base ho hb ht hj
    (A.gamma_plane D ho hb ht hj joins eq all) hub⟩

#print axioms clean_of_plane
#print axioms gamma_clean

end GNRS.Vortex.Forest
