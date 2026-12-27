import Proofs.Combinatorics.GNRSColumnChartSecondaryDraw
import Proofs.Combinatorics.GNRSColumnGeometrySuccess

/-!
# A finite secondary prescription valid for every interpolation draw

The set of incident coins is computed before any thinning. One fair
coin keeps the designated group. Prescribing the remaining incident
coins at the partner to be off suffices, including when the designated
group itself belongs to the incident list.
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
variable (run : ∀ c : Set R.Index → Bool, SecondaryRun A B P T j σ c)
  (k : T.Levels) (sub : (run (fun _ => false)).Nested k)

/-- All choices of the remaining coins and noises are unrestricted. -/
theorem prescribed (E : D.Eligible F r x y)
    (w : ((run (fun _ => false)).frame (T.slot k (.inl x)) sub).Suitable x)
    (accepted : (oldAt B x).Accepts w.group.raw r
      (vertex (T.piece (T.slot k (.inl x))) x w.first) σ)
    (hy : (point R y).2 ∈ T.band k)
    (flat : Region.Plateau r (1/10^106) (T.low k) (point R y).2) :
    ∃ (S : Finset (Set R.Index)) (v : Set R.Index → Bool), S.card ≤ 1600000003 ∧
      ∀ c, (∀ i ∈ S, c i = v i) →
      ∀ (draw : ∀ z, Noises ((run c).I z) n) (W : R.Signal), W 1 = (run c).signal draw →
        D.links.Pays r (1/10^160) F W x y ∧ D.links.Pays r (1/10^160) F W y x := by
  let H := run (fun _ => false)
  let K := (H.frame (T.slot k (.inl x)) sub).key x
  let z := T.slot k (.inl y)
  let d := H.component z sub
  let p := vertex (T.piece z) y hy
  let U := d.incident σ p
  let v := fun i : Set R.Index => decide (i = K)
  refine ⟨insert K U,v,?_,?_⟩
  · have h : U.card ≤ 1600000002 := d.incident_card σ (z := p) (T.here k _)
    exact (Finset.card_insert_le K U).trans (Nat.succ_le_succ h)
  intro c good draw W field
  have on : c K = true := by simpa [v] using good K (Finset.mem_insert_self ..)
  have off (i) (hi : i ∈ U) (kept : c i = true) : i = K := by
    rw [good i (Finset.mem_insert_of_mem hi)] at kept
    exact of_decide_eq_true kept
  exact (run c).pays draw k sub E w accepted hy flat on off field

#print axioms prescribed

end SecondaryRun

namespace Stage
variable {s : ℝ} (Z : D.Stage F r s M n) (h j : Noises Bool n) (σ : Bool)

/-- The stage's secondary draw satisfies the common mode quota. The
prescription can be chosen before exposing any group coin or noise. -/
theorem secondary_success (k : (Z.narrow h).Levels)
    (sub : (Z.secondaryRun h j σ (fun _ => false)).Nested k)
    (E : D.Eligible F r x y)
    (w : ((Z.secondaryRun h j σ (fun _ => false)).frame
      ((Z.narrow h).slot k (.inl x)) sub).Suitable x)
    (accepted : (oldAt Z.B x).Accepts w.group.raw r
      (vertex ((Z.narrow h).piece ((Z.narrow h).slot k (.inl x))) x w.first) σ)
    (hy : (point R y).2 ∈ (Z.narrow h).band k)
    (flat : Region.Plateau r (1/10^106) ((Z.narrow h).low k) (point R y).2) :
    ∃ (S : Finset (Set R.Index)) (v : Set R.Index → Bool), S.card ≤ 3200000008 ∧
      ∀ c, (∀ i ∈ S, c i = v i) → (Z.secondaryDraw h j σ c).Every (fun a =>
        D.links.Pays r (1/10^160) F a.P x y ∧ D.links.Pays r (1/10^160) F a.P y x) := by
  obtain ⟨S,v,size,works⟩ := SecondaryRun.prescribed (Z.secondaryRun h j σ) k sub
    E w accepted hy flat
  refine ⟨S,v,size.trans (by decide),fun c hc => ?_⟩
  apply Draw.every_map
  exact fun a => works c hc a _ rfl

#print axioms secondary_success

end Stage
end GNRS.Column.Root.Contour
