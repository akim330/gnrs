import Proofs.Combinatorics.GNRSAssemblyApices
import Proofs.Combinatorics.GNRSGeodesicClique
import Proofs.Combinatorics.GNRSExtendPrescribed

/-!
# Clique exclusion forced by uniform geodesic deletion

If every weighting permits deletion of a set covered by `s` ambient
shortest walks leaving a graph excluding the clique of order `r`,
then the original graph excludes the clique of order `r + 2*s`.
In particular the localization step of §11.3 needs no separate host
minor estimate. We use `Finset.card_biUnion_le_card_mul` for the
union without assuming that the paths are disjoint.
-/

noncomputable section
open scoped Classical
namespace GNRS.Geodesic
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {s k : ℕ}

/-- A subset of the union suffices. Endpoints and even whole walks
can repeat, and the list can be empty. -/
def Covered (G : SimpleGraph V) (l : V → V → ℝ) (s : ℕ) (Z : Set V) : Prop :=
  ∃ (a b : Fin s → V) (p : ∀ i, G.Walk (a i) (b i)),
    (∀ i, Signed.Minimizes l (p i)) ∧ ∀ x ∈ Z, ∃ i, x ∈ (p i).support

variable [Fintype V] (gc : G.Connected)

include gc in
/-- The deleted set may depend on *all* lengths. Only the order of
the excluded minor after deletion and the number of paths are fixed. -/
theorem excludes
    (source : ∀ l, Lengths G l → ∃ Z, Covered G l s Z ∧
      ¬ Minor (⊤ : SimpleGraph (Fin k)) (G.induce Zᶜ)) :
    ¬ Minor (⊤ : SimpleGraph (Fin (k + 2*s))) G := by
  rintro ⟨B,hc,hd,ht⟩
  obtain ⟨l,R,hl,_,sep⟩ := separated gc hc hd ht
  obtain ⟨Z,⟨a,b,p,hp,cover⟩,ex⟩ := source l hl
  let A := univ.biUnion (fun i => hits B (p i))
  have bound : A.card ≤ s * 2 := by
    simpa only [A,card_univ,Fintype.card_fin] using
      card_biUnion_le_card_mul univ (fun i => hits B (p i)) 2
        (fun i _ => two gc hl sep (hp i))
  have avoid : ∀ i ∈ Aᶜ, ∀ x ∈ B i, x ∉ Z := by
    intro i hi x hx hz
    obtain ⟨j,hj⟩ := cover x hz
    exact mem_compl.mp hi (mem_biUnion.mpr
      ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,x,hx,hj⟩⟩)
  have fewer := (remaining hc hd ht _ avoid).card_lt ex
  have lt : (Aᶜ).card < k := by simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using fewer
  have all := A.card_add_card_compl
  rw [Fintype.card_fin] at all
  omega

include gc in
/-- Simultaneous application of the combinatorial bound and the
metric localization. The host clique hypothesis is discharged by
reweighting once, independently of any weighting being embedded. -/
theorem prescribed {β : ℝ} (hb : 0 < β) (hs : 0 < s)
    (source : ∀ l, Lengths G l → ∃ Z, Covered G l s Z ∧
      (¬ Minor (⊤ : SimpleGraph (Fin k)) (G.induce Zᶜ)) ∧
      Componentwise (G.induce Zᶜ) β) :
    Prescribed G (Extend.factor (k + 2*s) β (1 / (8 * (s : ℝ)))) := by
  have ex : ¬ Minor (⊤ : SimpleGraph (Fin (k + 2*s))) G := by
    apply excludes gc
    intro l hl
    obtain ⟨Z,cover,ex,_⟩ := source l hl
    exact ⟨Z,cover,ex⟩
  apply Extend.prescribed_of_paths gc ex hb hs
  intro l hl
  obtain ⟨Z,cover,_,comp⟩ := source l hl
  exact ⟨Z,comp,cover⟩

#print axioms Covered
#print axioms excludes
#print axioms prescribed

end GNRS.Geodesic
