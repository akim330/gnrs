import Proofs.Combinatorics.GNRSColumnSeparationNarrow
import Proofs.Combinatorics.GNRSColumnGeometryBatch

/-!
# The actual secondary batch on the designated coin event

Turn on the admitted seed's coin and turn off every other incident
coin at the partner. No condition on other coins at the seed is
required. Both conclusions are uniform in all noise values.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Secondary.Component
open SimpleGraph Problem Links.Schedule Separation

variable {V N : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r u v : ℝ} {x y : V}
  {I J : Set ℝ} {S : D.Region J} {T : D.Region I} {n m : ℕ} {j : Fin (n+1)}
  {A : D.Valid (1/10^70) r false (F 0)} {B : D.Valid (1/10^106) r true (F 1)}
  {H : Secondary A B T J u v j}
  (c : H.Component S) (σ : Bool) (coins : Set R.Index → Bool) (hm : 0 < m)
  (draw : ∀ b : H.Kept S σ coins, Region.SecondarySlots (b.1.clip c).A N Unit m)
  (indep : ∀ b d, b ≠ d → Disjoint (draw b).used (draw d).used)
  (a : Noises N m)

/-- The seed remains in the active list and has the necessary support
even if a different seed was used as the representative. -/
theorem secondary_moved (h : H.Suitable x) (here : S.Here (.inl x))
    (accepted : (oldAt B x).Accepts h.group.raw r (vertex S x h.first) σ)
    (on : coins (H.key x) = true) :
    2*(1/10^160)*r ≤
      |((c.batch σ coins hm draw indep).award (by norm_num) a).signal
        (F 1) (1/10^106) (point R x) - (F 1).field (point R x)| :=
  h.moved c here accepted (c.batch σ coins hm draw indep) a
    ⟨h.active here accepted,on⟩ rfl

/-- The partner has no active group on this event, even if the same
coin has been used in another narrow-band component. -/
theorem secondary_untouched (hx : (point R x).2 ∈ I) (hy : (point R y).2 ∈ J)
    (here : S.Here (.inl y)) (far : r ≤ distance G l x y)
    (chosen : Set R.Index) (mem : Sum.inl x ∈ chosen)
    (off : ∀ i ∈ c.incident σ (vertex S y hy), coins i = true → i = chosen) :
    ((c.batch σ coins hm draw indep).award (by norm_num) a).signal
      (F 1) (1/10^106) (point R y) = (F 1).field (point R y) :=
  (c.batch σ coins hm draw indep).untouched a hy
    (fun b => c.isolated σ hx hy here far chosen mem coins off b.1 b.2)

#print axioms secondary_moved
#print axioms secondary_untouched

end GNRS.Column.Root.Contour.Secondary.Component
