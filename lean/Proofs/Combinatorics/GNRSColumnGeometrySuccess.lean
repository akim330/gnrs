import Proofs.Combinatorics.GNRSColumnGeometryRun
import Proofs.Combinatorics.GNRSColumnSeparationBatch

/-!
# Actual payment on the designated secondary coin event

The target endpoint's broad and narrow components are the ones read
by the simultaneous tiling update. Fix its group coin on and every
other coin incident to the partner off. The resulting signal moves
at the admitted endpoint and stays fixed at the partner, for every
realization of the interpolation table.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Separation Links.Schedule Interpolation Competition
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r M : ℝ} {x y : V}
  {n : ℕ} {j : Fin (n+1)} {σ : Bool} {coins : Set R.Index → Bool}
  {A : D.Valid (1/10^70) r false (F 0)} {B : D.Valid (1/10^106) r true (F 1)}
  {P : Tiles D M (r/10^64) n} {T : Tiles D M (r/10^100) n}

namespace SecondaryRun
variable (H : SecondaryRun A B P T j σ coins)

/-- The broad component read at the narrow origin is also the one
that would have been selected directly at the represented column. -/
lemma broad_slot (k : T.Levels) (sub : H.Nested k) (i : R.Index) :
    H.broad (T.slot k i) = (P.catalog (H.outer k)).get i := by
  let C := P.catalog (H.outer k)
  exact (C.canonical _ _ (C.subordinate (T.catalog k) sub (T.here k i))).symm

lemma broad_here (k : T.Levels) (sub : H.Nested k) (i : R.Index) :
    (H.broad (T.slot k i)).Here i := by
  rw [H.broad_slot k sub]
  exact (P.catalog _).here i

/-- In a nested band all tables use the chosen group batch. The
equality of signals avoids transports between dependent tag types. -/
lemma read (z : T.Site) (sub : H.Nested z.1) :
    ∀ a : Noises (H.I z) n, ∃ b : Noises ((H.component z sub).Inputs σ coins) n,
      (H.award z a).signal (F 1) (1/10^106) =
        (((H.component z sub).assigned σ coins H.hm).award (by norm_num) b).signal
          (F 1) (1/10^106) := by
  unfold award I ι plan
  rw [dite_eq_left sub]
  exact fun a => ⟨a,rfl⟩


/-- The transient physical field, before storing any rebase. -/
def signal (draw : ∀ z, Noises (H.I z) n) : R.Index × ℝ → ℝ :=
  (Joint.combined T.loc (fun z => H.award z (draw z))).signal (F 1) (1/10^106)

variable (draw : ∀ z, Noises (H.I z) n) (k : T.Levels) (sub : H.Nested k)

include H in
lemma location (flat : Region.Plateau r (1/10^106) (T.low k) (point R x).2) :
    T.loc (point R x) = some (T.slot k (.inl x)) := by
  apply T.loc_of_interior _ _ (T.here k (.inl x))
  change (point R x).2 ∈ Set.Ioo (T.low k) (T.low k + r/10^100)
  constructor <;> linarith only [H.pos,flat.1,flat.2]

/-- An admitted endpoint moves whenever its own coin is on. -/
theorem moved (h : (H.frame (T.slot k (.inl x)) sub).Suitable x)
    (accepted : (oldAt B x).Accepts h.group.raw r
      (vertex (T.piece (T.slot k (.inl x))) x h.first) σ)
    (on : coins ((H.frame (T.slot k (.inl x)) sub).key x) = true) :
    2*(1/10^160)*r ≤ |H.signal draw (point R x) - (F 1).field (point R x)| := by
  let z := T.slot k (.inl x)
  let c := H.component z sub
  obtain ⟨a,eq⟩ := H.read z sub (draw z)
  rw [signal,Joint.signal_at _ (H.location k h.narrow),eq]
  exact c.secondary_moved σ coins H.hm (c.slots σ coins n) (c.independent σ coins n)
    a h (T.here k _) accepted on


/-- Restrict only the partner's incident coins. A designated group
visible also in this component is ruled out by the distance bound. -/
theorem untouched (hx : (point R x).2 ∈ T.band k) (hy : (point R y).2 ∈ T.band k)
    (flat : Region.Plateau r (1/10^106) (T.low k) (point R y).2)
    (far : r ≤ distance G l x y) (chosen : Set R.Index) (mem : Sum.inl x ∈ chosen)
    (off : ∀ i ∈ (H.component (T.slot k (.inl y)) sub).incident σ
      (vertex (T.piece (T.slot k (.inl y))) y hy), coins i = true → i = chosen) :
    H.signal draw (point R y) = (F 1).field (point R y) := by
  let z := T.slot k (.inl y)
  let c := H.component z sub
  obtain ⟨a,eq⟩ := H.read z sub (draw z)
  rw [signal,Joint.signal_at _ (H.location k flat),eq]
  exact c.secondary_untouched σ coins H.hm (c.slots σ coins n) (c.independent σ coins n)
    a (sub hx) hy (T.here k _) far chosen mem off

/-- Payment for either ordering of the pair by the actual combined
winner and its transient field. -/
theorem pays (E : D.Eligible F r x y)
    (h : (H.frame (T.slot k (.inl x)) sub).Suitable x)
    (accepted : (oldAt B x).Accepts h.group.raw r
      (vertex (T.piece (T.slot k (.inl x))) x h.first) σ)
    (hy : (point R y).2 ∈ T.band k)
    (flat : Region.Plateau r (1/10^106) (T.low k) (point R y).2)
    (on : coins ((H.frame (T.slot k (.inl x)) sub).key x) = true)
    (off : ∀ i ∈ (H.component (T.slot k (.inl y)) sub).incident σ
      (vertex (T.piece (T.slot k (.inl y))) y hy), coins i = true →
        i = (H.frame (T.slot k (.inl x)) sub).key x)
    {W : R.Signal} (field : W 1 = H.signal draw) :
    D.links.Pays r (1/10^160) F W x y ∧ D.links.Pays r (1/10^160) F W y x := by
  apply E.moves (s := 1)
  · rw [field]
    exact H.moved draw k sub h accepted on
  rw [field]
  exact H.untouched draw k sub h.first hy flat E.far _ h.member off


#print axioms broad_slot
#print axioms broad_here
#print axioms read
#print axioms signal
#print axioms location
#print axioms moved
#print axioms untouched
#print axioms pays

end SecondaryRun
end GNRS.Column.Root.Contour
