import Proofs.Combinatorics.GNRSVortexRebuild

/-!
# From the combinatorial cut to a one-vortex sphere

Once the complementary base excludes the two Kuratowski minors and
the indicated order is clean, the repaired bags supply the exact
sphere input of §11.2 of `Papers/gnrs-article.tex`. Uniform path
and bag bounds are functions only of the original parameters.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Steiner

variable {V : Type*} {G : SimpleGraph V} {g p w : ℕ}

/-- A larger bag bound leaves the same sphere witness valid. -/
lemma Sphere.mono {u : ℕ} (h : Sphere G w) (le : w ≤ u) : Sphere G u := by
  obtain ⟨F, Z, n, ex, ⟨H⟩⟩ := h
  exact ⟨F, Z, n, ex, ⟨{ H with small := fun i => (H.small i).trans le }⟩⟩

namespace Core

variable [Fintype V] (C : Core G g p w)
  {l : V → V → ℝ} (A : Forest G C.F C.Y C.T l)
  {B : SimpleGraph (C.Y ⊕ Fin C.q)} {J : Set (Sym2 (C.Y ⊕ Fin C.q))}
  {o : Fin C.r}

local notation "U" => A.keep C.π B J
local notation "R" => A.gamma C.π B J
local notation "Z" => A.cut (A.keep C.π B J)

/-- Exact conclusion at the actual number of poles and residual
edges. The hypothesis on boundary positions applies to all flags
at retained vertices, including every flag at a pole. -/
theorem cut_sphere (ho : (A.poles C.π).graph ≤ B) (ht : B.IsTree)
    (hj : J ⊆ (auxiliary C.F C.Y C.T C.π).edgeSet \ B.edgeSet)
    (hub : ∀ i, C.D.tail i ∈ A.retained U → C.D.place R i = C.D.place R o)
    (ex : Trace.TwoExcluded ((internal C.F C.Y).induce Zᶜ))
    (clean : Clean ((internal C.F C.Y).induce Zᶜ) {x | x.val ∈ C.T}
      (C.D.postPos C.flag R o Z)) :
    Sphere (G.induce Zᶜ) ((2 * (Nat.card (Fin C.q) - 1 + J.ncard) + 1) * w) :=
  ⟨_, _, _, ex, ⟨A.rebuilt C.D C.parts C.pole C.base C.bag C.small C.site
    C.occurs C.extra ho ht hj hub clean⟩⟩

/-- The number of selected starts needed in the worst case. -/
def startsBound (g p : ℕ) : ℕ := 2 * (max 1 p - 1 + g)

/-- Pad the geodesic cover to a positive size for localization.
When the set to delete is empty this only adds a harmless path. -/
def pathBound (g p : ℕ) : ℕ := max 1 (startsBound g p)

/-- A deleted index contributes at most one full old bag everywhere. -/
def bagBound (g p w : ℕ) : ℕ := (startsBound g p + 1) * w

lemma pathBound_pos (g p : ℕ) : 0 < pathBound g p :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

omit [Fintype V] in
lemma count_le (hJ : J.ncard = C.genus) :
    2 * (Nat.card (Fin C.q) - 1 + J.ncard) ≤ startsBound g p := by
  rw [Nat.card_fin, hJ]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.sub_le_sub_right C.poles _) C.genus_le)

/-- At the fixed parameter bounds, the exterior is a sphere and
the deleted vertices have an ambient geodesic cover. -/
theorem uniform (ho : (A.poles C.π).graph ≤ B) (ht : B.IsTree)
    (hj : J ⊆ (auxiliary C.F C.Y C.T C.π).edgeSet \ B.edgeSet)
    (hJ : J.ncard = C.genus)
    (hub : ∀ i, C.D.tail i ∈ A.retained U → C.D.place R i = C.D.place R o)
    (ex : Trace.TwoExcluded ((internal C.F C.Y).induce Zᶜ))
    (clean : Clean ((internal C.F C.Y).induce Zᶜ) {x | x.val ∈ C.T}
      (C.D.postPos C.flag R o Z)) :
    Geodesic.Covered G l (pathBound g p) Z ∧ Sphere (G.induce Zᶜ) (bagBound g p w) := by
  have le := C.count_le hJ
  exact ⟨A.covered _ ((A.count_keep C.π B J ho ht).trans (le.trans (le_max_right _ _)))
      (Set.Subset.refl _),
    (C.cut_sphere A ho ht hj hub ex clean).mono (Nat.mul_le_mul_right w (Nat.succ_le_succ le))⟩

#print axioms Sphere.mono
#print axioms cut_sphere
#print axioms pathBound_pos
#print axioms count_le
#print axioms uniform

end Core
end GNRS.Vortex
