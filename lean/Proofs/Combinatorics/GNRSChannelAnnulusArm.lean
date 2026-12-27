import Proofs.Combinatorics.GNRSChannelAnnulusLeg

/-!
# Tracing each selected column inward

Cut just before and after the interval used on an intermediate
wheel. The two remaining lists are strictly on opposite sides,
including the whole radial path interior on each side.
-/

noncomputable section
namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List

variable {V : Type*} {G : SimpleGraph V} {n d a b r : ℕ} (U : Channel G n d)

/-- The outward portion after leaving row r, excluding the last
point on that row. -/
def stem (r b : ℕ) (i : Fin n) := U.mid r i ++ U.leg (r+1) b i

theorem stem_sub (_rb : r < b) (bd : b ≤ d) (i : Fin n) :
    nodes (U.stem r b i) ⊆ nodes (U.mid r i) ∪ U.privatePath (r+1) b i := by
  intro z hz
  exact (List.mem_append.mp hz).imp_right fun t => U.leg_sub (a := r+1) (by omega) bd i t

theorem stem_clear (rb : r < b) (bd : b ≤ d) (i : Fin n) :
    Disjoint (nodes (U.stem r b i)) (nodes (U.wheel r).rim) := by
  apply Set.disjoint_left.mpr
  intro z hz m
  rcases List.mem_append.mp hz with h|h
  · exact Set.disjoint_left.mp (U.clear r (by omega) i r (by omega)) h m
  rcases U.leg_sub (a := r+1) (by omega) bd i h with rfl|⟨s,l,sb,t|t⟩
  · exact Set.disjoint_left.mp (U.apart b bd r (by omega) (by omega))
      (U.stop_rim (by omega) bd i) m
  · exact Set.disjoint_left.mp (U.apart s (by omega) r (by omega) (by omega))
      ((U.wheel s).sub _ t) m
  exact Set.disjoint_left.mp (U.clear s (by omega) i r (by omega)) t m

theorem stem_line (rb : r < b) (bd : b ≤ d) (i : Fin n) :
    Line G (U.start r i) (U.stop (b-1) i) (U.start r i :: U.stem r b i) := by
  have p : Line G (U.start r i) (U.stop r i)
      ((U.start r i :: U.mid r i) ++ [U.stop r i]) := U.path r (by omega) i
  refine p.prepend (U.leg_line (by omega) rb bd i) ?_
  intro z hz m
  rcases List.mem_append.mp hz with t|u
  · have old : z ∈ U.column r (r+1) i := by
      refine ⟨r,le_rfl,by omega,?_⟩
      rcases List.mem_cons.mp t with rfl|h
      · exact .inl (U.first r (by omega) i)
      exact .inr h
    exact (Set.disjoint_left.mp (U.column_before (r := r+1) (q := b-(r+1))
      (by omega) i) old (U.leg_band (by omega) rb bd i m)).elim
  exact List.mem_singleton.mp u

theorem inward (ar : a ≤ r) (rb : r < b) (i : Fin n) :
    (U.leg a b i).reverse =
      (U.stem r b i).reverse ++ (U.run r i).reverse ++ (U.track a r i).reverse := by
  rw [U.leg_at ar rb]
  simp [stem]

/-- The bar touches an intermediate wheel in the specified whole
interval. No extra vertices of that wheel occur in the bar. -/
theorem leg_rim (ha : 1 ≤ a) (ar : a ≤ r) (rb : r < b) (bd : b ≤ d) (i : Fin n) :
    nodes (U.leg a b i) ∩ nodes (U.wheel r).rim = nodes (U.run r i) := by
  have e : U.leg a b i = U.track a r i ++ U.run r i ++ U.stem r b i := by
    rw [U.leg_at ar rb]
    simp [stem]
  ext z
  rw [e]
  constructor
  · rintro ⟨hz,m⟩
    rcases List.mem_append.mp hz with t|s
    · exact (List.mem_append.mp t).resolve_left fun u =>
        Set.disjoint_left.mp (U.column_rim (b := r) (by omega) i) (U.track_sub ha
          (by omega) i u) m
    exact (Set.disjoint_left.mp (U.stem_clear rb bd i) s m).elim
  intro h
  exact ⟨List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h))),
    (U.wheel r).sub _ (U.run_sub (by omega) (by omega) i h)⟩

theorem leg_pin (ha : 1 ≤ a) (bd : b ≤ d) (i : Fin n) :
    ∀ z ∈ U.leg a b i, z ∈ (U.wheel b).rim → z = U.stop (b-1) i := by
  intro z hz m
  exact (U.leg_sub ha bd i hz).resolve_right fun t =>
    Set.disjoint_left.mp (U.column_rim bd i) t m

#print axioms stem_sub
#print axioms stem_clear
#print axioms stem_line
#print axioms inward
#print axioms leg_rim
#print axioms leg_pin

end GNRS.Flat.Channel
