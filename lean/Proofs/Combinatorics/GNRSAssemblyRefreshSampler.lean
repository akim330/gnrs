import Proofs.Combinatorics.GNRSAssemblyRefreshFrozen

/-!
# One simultaneous separator law for a prepared tree

This finishes the sampling argument of §8 of `Papers/gnrs-article.tex`
for a fixed preparation. A common finite grid contains the levels of
both signs at every slot and every node. Average the two signed tree
measures and divide by the slot count. The positive sign alone supplies
the frozen threshold tests and both signs together give the prescribed
height and upper bound. The preparation and averaging over the fresh
perturbations are separate from this theorem.
-/

noncomputable section
namespace GNRS.Assembly.Slots
open SimpleGraph Problem Refresh Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n m : ℕ} {M : ℝ}
  {T : Decomposition G n} {h : V → ℝ} {l d : V → V → ℝ}
  {F : Fin (n+1) → Fin m → V → ℝ} {S : Fin (n+1) → Finset (Fin m)}

namespace Prepared

/-- Choose one finite threshold distribution for the entire preparation. -/
theorem grid (prep : Prepared T M h d F S) (hM : 0 ≤ M) :
    ∃ g : Grid, g.M = M ∧ (∀ i, g.Exact (plus h (F i))) ∧
      ∀ i, g.Exact (minus h (F i)) := by
  let f (a : Bool × Fin (n+1) × Fin m × V) :=
    if a.1 then plus h (F a.2.1) a.2.2.1 a.2.2.2 else minus h (F a.2.1) a.2.2.1 a.2.2.2
  obtain ⟨g,hg,real⟩ := Grid.exists_grid (univ.image f) hM (by
    intro v hv
    obtain ⟨⟨b,i,p,x⟩,_,rfl⟩ := mem_image.mp hv
    cases b
    · exact abs_le.mp ((prep.room i).2 p x)
    · exact abs_le.mp ((prep.room i).1 p x))
  exact ⟨g,hg,fun i p x => real _ (mem_image_of_mem f (mem_univ (true,i,p,x))),
    fun i p x => real _ (mem_image_of_mem f (mem_univ (false,i,p,x)))⟩

/-- The same positive-sign tree sample works for every parent-side bit
and every frozen interval, even when the initial update itself changes
the chosen slot. -/
theorem sampler (prep : Prepared T M h (distance G l) F S)
    (gc : G.Connected) (hl : Lengths G l) (hm : 0 < m) (hM : 0 ≤ M)
    (hh : ∀ x y, |h x - h y| ≤ distance G l x y) :
    ∃ L : Law V, Fits (distance G l) h L ∧ Carries T M h F S L := by
  obtain ⟨g,hg,pos,neg⟩ := prep.grid hM
  subst M
  obtain ⟨A⟩ := Sample.exists_sample (T := T) (S := S) pos (fun i hi => (prep.move i hi).1)
  obtain ⟨B⟩ := Sample.exists_sample (T := T) (S := S) neg (fun i hi => (prep.move i hi).2)
  let U := A.law.plus B.law
  let L := U.scale (1 / (2 * m)) (by positivity)
  have mass (x : V) : L.oneMass x = g.M + h x := by
    have norm : L.oneMass x = 1 / (2 * m) * U.oneMass x := by
      simp only [L, Law.oneMass, Law.scale, mul_sum, mul_ite, mul_zero]
      rfl
    obtain ⟨i,hx⟩ := T.cover x
    have add : U.oneMass x = A.law.oneMass x + B.law.oneMass x :=
      RadialEdge.level_plus _ _ _
    rw [norm, add, A.oneMass hx, B.oneMass hx, ← sum_add_distrib]
    have cancel (p : Fin m) :
        g.M + plus h (F i) p x + (g.M + minus h (F i) p x) = 2 * (g.M + h x) := by
      simp only [plus, minus, Pi.add_apply, Pi.sub_apply]
      ring
    simp only [cancel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have scaled (x y : V) :
      2 * (m : ℝ) * L.cost x y = A.law.cost x y + B.law.cost x y := by
    rw [show L = U.scale (1 / (2 * m)) (by positivity) from rfl, Law.scale_cost,
      show U = A.law.plus B.law from rfl, Law.plus_cost]
    field_simp
  refine ⟨L, ⟨fun x y => by rw [mass, mass, add_sub_add_left_eq_sub], ?_⟩, ?_⟩
  · -- Each original edge is visible in a common bag. Within that bag
    -- the scalar variation bound applies separately at every slot.
    have edge (x y : V) (e : G.Adj x y) : L.cost x y ≤ l x y := by
      obtain ⟨i,hx,hy⟩ := T.edge e
      apply le_trans _ (hl.dist_le_edge gc e)
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (m : ℝ))
      rw [scaled, A.cost hx hy, B.cost hx hy, ← sum_add_distrib]
      calc
        _ ≤ ∑ _p : Fin m, 2 * distance G l x y := by
          refine sum_le_sum fun p _ => ?_
          simp only [plus, minus, Pi.add_apply, Pi.sub_apply]
          rw [show h x + F i p x - (h y + F i p y) =
                h x - h y + (F i p x - F i p y) by ring,
            show h x - F i p x - (h y - F i p y) =
                h x - h y - (F i p x - F i p y) by ring]
          obtain ⟨eq,le⟩ := RadialEdge.signed_sweeps _ _ _ (hh x y) (prep.lip i p x y)
          linarith only [eq,le]
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    intro x y
    obtain ⟨p,hp⟩ := hl.shortest gc x y
    rw [distance_eq hp]
    exact along_walk L.cost_self L.triangle edge p
  · -- At the terminal singleton the old tip already supplies the
    -- vertex, so stop at the last original bag.
    intro i j t u _ tu td _ out y hy z hz p off
    obtain ⟨b,hb,bd⟩ := A.frozen (T.chain i) (le_min tu td) (min_le_right ..)
      out hy hz p (fun a ta au => off a ta (le_min_iff.mp au).1 (le_min_iff.mp au).2)
    refine ⟨b,hb,bd.trans ?_⟩
    rw [scaled]
    exact le_add_of_nonneg_right (B.law.nonneg _ _)

#print axioms grid
#print axioms sampler

end Prepared
end GNRS.Assembly.Slots
