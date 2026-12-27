import Proofs.Combinatorics.GNRSSurgeryShapeStages

/-!
# The surgery step follows from its stages

The connectivity test between the two rings needs no stage of its own.
It is `ThreeCuts.split` in the common graph of the two rings.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip Function

universe u

section Weaken
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V}
  {q m n d c e t s c₀ e₀ w w' κ ℓ k n' d' : ℕ} {f : Fin q → List V} {cell : Fin q → Set V}
  {net : Fin q → SimpleGraph V} {A : Surface S (Set.range f) m} {i : Fin q}
  {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
  {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}

theorem Setting.weaken {c₁ e₁ : ℕ} (u : Setting t s c₀ e₀ G S Z A cell net i a h g W K H)
    (hc : c₁ ≤ c₀) (he : e₁ ≤ e₀) : Setting t s c₁ e₁ G S Z A cell net i a h g W K H :=
  { u with low := hc.trans u.low, high := (Nat.add_le_add_left he c).trans u.high }

/-- A larger bound on the number of deleted vertices. -/
def Successor.more {b m' : ℕ} (R : Successor t G S Z f cell net i b m' w n' d')
    (le : w ≤ w') : Successor t G S Z f cell net i b m' w' n' d' :=
  { R with small := R.small.trans le }

theorem One.more (o : One t κ s G S Z f cell net i m w n' d' a) (le : w ≤ w') :
    One t κ s G S Z f cell net i m w' n' d' a := by
  obtain ⟨m',hm,R,rest⟩ := o
  exact ⟨m',hm,R.more le,rest⟩

theorem Two.more (o : Two t ℓ k s G S Z f cell net i m w n' d' a) (le : w ≤ w') :
    Two t ℓ k s G S Z f cell net i m w' n' d' a := by
  obtain ⟨R,rest⟩ := o
  exact ⟨R.more le,rest⟩

/-- Many paths between the two rings, or a small separator. -/
theorem Twin.test {n₁ d₁ p r c₁ q₁ : ℕ} (tw : Twin a A h g W K ℓ n₁ d₁)
    (hp : 0 < p) (pr : p < r) (hc : 9 ≤ c₁) (wide : p ≤ n₁) (deep : r+c₁+q₁+1 < d₁) :
    ∃ (D₀ : Column.Rotation (tw.act 0).P) (D₁ : Column.Rotation (tw.act 1).P)
      (b : tw.Cut 0 D₀ r c₁ q₁) (b' : tw.Cut 1 D₁ r c₁ q₁)
      (x : Fin p → Fin (tw.cols 0)) (y : Fin p → Fin (tw.cols 1)),
      (tw.act 0).Cuts D₀ ∧ (tw.act 1).Cuts D₁ ∧
      Injective x ∧ Injective y ∧ ((∃ X, b.Division b' x y X) ∨ b.linked b' x y) := by
  obtain ⟨D₀,u⟩ := (tw.act 0).cuts
  obtain ⟨D₁,v⟩ := (tw.act 1).cuts
  obtain ⟨b⟩ := u.nest.three (q := q₁) (by omega : 1 ≤ r) hc (deep.trans_le (tw.depth 0))
  obtain ⟨b'⟩ := v.nest.three (q := q₁) (by omega : 1 ≤ r) hc (deep.trans_le (tw.depth 1))
  have ix := Fin.castLE_injective (wide.trans (tw.many 0))
  have iy := Fin.castLE_injective (wide.trans (tw.many 1))
  exact ⟨D₀,D₁,b,b',_,_,u,v,ix,iy,b.split b' tw.dis ix iy hp pr pr⟩

end Weaken

/-- The six stages give the surgery step. -/
theorem stepping_of_parts {t κ ℓ k s : ℕ} (extract : Extracting.{u} t s)
    (cap : Capping.{u} t κ s) (opening : Opening.{u} t s) (join : Joining.{u} t κ ℓ s)
    (part : Parting.{u} t ℓ s) (close : Closing.{u} t ℓ k s) : Stepping.{u} t κ ℓ k s := by
  intro n' d'
  -- Parameters are chosen from the last stage backwards.
  obtain ⟨p,r,c₁,q₁,n₁,d₁,w₁,hp,pr,hc,join⟩ := join n' d'
  obtain ⟨n₂,d₂,w₂,close⟩ := close n' d'
  obtain ⟨n₃,d₃,part⟩ := part p r c₁ q₁ n₂ d₂
  obtain ⟨kt,rt,ct,et,opening⟩ :=
    opening ℓ (n₁+n₃+p) (d₁+d₃+(r+c₁+q₁+2))
  obtain ⟨kf,rf,cf,ef,cap⟩ := cap n' d'
  obtain ⟨N₀,D₀,K₀,w,four,extract⟩ := extract (fun b => if b then kt else kf)
    (fun b => if b then rt else rf) (ct+cf) (et+ef)
  refine ⟨N₀,D₀,K₀,w+p+w₁+w₂,four,?_⟩
  intro V _ G S Z q m f cell net A i n d a sys faith no supp clean hn hd turb
  obtain ⟨rev,D,c,e,h,g,W,K,H,small,set,⟨ex⟩⟩ :=
    extract a ⟨sys,faith,no,supp,clean⟩ hn hd turb
  cases rev
  · left
    exact (cap small (set.weaken (by omega) (by omega)) ex).more (by omega)
  obtain ⟨tw⟩ := opening (set.weaken (by omega) (by omega)) ex
  have plain := set.weaken (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨D₁,D₂,b,b',x,y,u,v,ix,iy,⟨X,div⟩|many⟩ :=
    tw.test (q₁ := q₁) hp pr hc (by omega) (by omega)
  · right
    obtain ⟨halves⟩ := part tw D₁ D₂ b b' x y X (by omega) (by omega) plain div
    have bound : (W ∪ X).ncard ≤ w+p :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add small div.small.le)
    exact (close tw X plain bound halves).more (by omega)
  left
  exact (join tw D₁ D₂ b b' x y u v (by omega) (by omega) small plain ix iy many).more (by omega)

#print axioms Twin.test
#print axioms stepping_of_parts
end GNRS.Tiles
