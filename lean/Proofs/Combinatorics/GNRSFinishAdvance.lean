import Proofs.Combinatorics.GNRSFinishReplace
import Proofs.Combinatorics.GNRSFinishInherit
import Proofs.Combinatorics.GNRSSurgeryDescent

/-!
# Each surgery lowers the total weight

Take a cell that is not calm. Its triple has g and k positive and u at
least two, since otherwise the empty family or the cross in a crooked
transaction would contradict a bound. The surgery gives one lighter
cell or two cells whose weights add up to less than the old weight.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {S T Z : Set V} {M : List V}
  {N D N₁ D₁ σ t q γ b m' w n' d' : ℕ} {c : Bounds}

/-- A cell that is not calm has a turbulent channel and a triple which
allows all three kinds of decrease. -/
theorem Loaded.active {K τ : ℕ} (h : Loaded c E T Z M N D τ) (hK : 4 ≤ K) (hN : 10 ≤ N)
    (hD : c.s+13 ≤ D) (bad : ¬ Calm E T Z M K) :
    ∃ (n d : ℕ) (a : Active E T Z M n d) (g u k : ℕ), N ≤ n ∧ D ≤ d ∧ a.Turbulent K ∧
      g+1 ≤ c.g ∧ u+1 ≤ c.u ∧ k+1 ≤ c.k ∧ 1 ≤ u ∧ a.Held c (g+1) (u+1) (k+1) ∧
      weight c.u c.k (g+1) (u+1) (k+1) ≤ τ := by
  obtain ⟨n,d,hn,hd,a,g,u,k,hg,hu,hk,held,le⟩ := h
  have turb : a.Turbulent K := by
    by_contra no
    exact bad (.inr ⟨n,d,a,by omega,no⟩)
  have pg := Active.thick_pos (by omega) (by omega) held.thick
  have pu := Active.nested_pos (by omega) (by omega) held.nested
  have pk := Active.leap_pos (by omega) (by omega) held.leap
  have two : u ≠ 1 := by
    rintro rfl
    exact turb.cross hK (by omega) (by omega) held.nested
  obtain ⟨g,rfl⟩ : ∃ j, g = j+1 := ⟨g-1,by omega⟩
  obtain ⟨u,rfl⟩ : ∃ j, u = j+1 := ⟨u-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  exact ⟨n,d,a,g,u,k,hn,hd,turb,hg,hu,hk,by omega,held,le⟩

/-- The common end of the three cases. -/
theorem Stage.advance (x : Stage c t G S Z q γ N₁ D₁ σ) {i : Fin q}
    (R : Successor t G S Z x.f x.cell x.net i b m' w n' d')
    (hN : N ≤ N₁) (hD : D ≤ D₁) (hn : N ≤ n') (hd : D ≤ d') (hb : b ≤ 2)
    (g u k : Fin b → ℕ) (hg : ∀ j, g j ≤ c.g) (hu : ∀ j, u j ≤ c.u) (hk : ∀ j, k j ≤ c.k)
    (held : ∀ j, (R.act j).Held c (g j) (u j) (k j))
    (less : ∑ j, weight c.u c.k (g j) (u j) (k j) < x.load i)
    (lo : γ + (q-1+b) ≤ m') (hi : m' ≤ γ + (q-1+b) + 2) :
    ∃ (H : SimpleGraph V) (S' Z' : Set V) (q' γ' : ℕ),
      0 < σ ∧ Nonempty (Stage c t H S' Z' q' γ' N D (σ-1)) ∧
      Z'.ncard ≤ Z.ncard + w ∧ γ' ≤ γ+2 ∧ q' ≤ q+1 ∧
      ∀ a g p k, Z'.ncard ≤ a → Central H S' a g p k → Central G S a g p k := by
  have one : ({i} : Set (Fin q)).ncard = 1 := Set.ncard_singleton i
  have pos := i.isLt
  obtain ⟨p,y⟩ := x.replace R hN hD (fun j => weight c.u c.k (g j) (u j) (k j))
    (fun j => ⟨_,_,hn.trans (R.wide j),hd.trans (R.depth j),R.act j,g j,u j,k j,
      hg j,hu j,hk j,held j,le_rfl⟩) less
    (γ' := m' - (q-1+b)) (by rw [one]; omega)
  refine ⟨R.H,R.S',Z ∪ R.W,_,_,p,y,?_,by omega,by omega,fun _ _ _ _ le z => R.back le z⟩
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left R.small _)

/-- The two local statements give the hypothesis of the induction. -/
theorem advances {ℓ h n₀ : ℕ} (v : c.Valid t) (order : 2*c.k ≤ h+1)
    (step : Stepping.{u} t c.κ ℓ h c.s)
    (fall : Descent.{u} c.κ ℓ h c.s n₀ c.g c.u c.k c.L) : Advances.{u} c t := by
  intro σ N D
  obtain ⟨N₀,D₀,K,w,hK,act⟩ := step (max N (max n₀ 1)) D
  refine ⟨max (max N N₀) 10,max (max D D₀) (c.s+13),K,w,hK,?_⟩
  intro V _ G S Z q γ x
  by_cases calm : ∀ i, Calm (x.net i) (x.cell i) Z (x.f i) K
  · exact .inl calm
  right
  obtain ⟨i,bad⟩ := not_forall.mp calm
  obtain ⟨n,d,a,g,u,k,hn,hd,turb,hg,hu,hk,pu,held,le⟩ :=
    (x.cells i).active hK (by omega) (by omega) bad
  have euler := x.euler
  have pos := i.isLt
  rcases act a x.sys x.faith x.no x.supp x.clean (by omega) (by omega) turb with
    ⟨m',hm,R,f,r,e,D₁,l,room,cut,o,rec⟩ |
    ⟨R,f₁,f₂,r₁,r₂,e,D₁,l,z,y₁,y₂,B,room,cut,o,part,cases⟩
  · -- A handle or crosscap was recorded. The other two bounds start again.
    have new := fall.one a R.press (R.act 0) f r e g D₁ l (by omega)
      (((le_max_left _ _).trans (le_max_right _ _)).trans (R.wide 0)) room cut o rec held.thick
    have base := R.held v 0
    refine x.advance R (by omega) (by omega) (le_max_left _ _) le_rfl (by omega)
      (fun _ => g) (fun _ => c.u) (fun _ => c.k) (fun _ => by omega) (fun _ => le_rfl)
      (fun _ => le_rfl) ?_ ?_ (by omega) (by omega)
    · intro j
      obtain rfl := Subsingleton.elim 0 j
      exact ⟨new,base.nested,base.leap⟩
    simpa using (weight_one pu).trans_le le
  have w₁ := (le_max_right N (max n₀ 1)).trans (R.wide 0)
  have w₂ := (le_max_right N (max n₀ 1)).trans (R.wide 1)
  have spare : 0 < c.s := by have := v.rows; omega
  -- A split does not lower the genus bound, and both children inherit it.
  have g₁ := part.first.thick R.press cut o room spare (by omega) held.thick
  have g₂ := part.second.thick R.press cut o room spare (by omega) held.thick
  have base := R.held v
  rcases cases with ⟨c₁,c₂⟩ | cross
  · -- Both children have a cross, so each loses one.
    obtain ⟨u₁,u₂⟩ := fall.nested a R.press (R.act 0) (R.act 1) f₁ f₂ r₁ r₂ e u D₁ l z y₁ y₂ B
      (by omega) (by omega) (by omega) room cut o part c₁ c₂ held.nested
    refine x.advance R (by omega) (by omega) (le_max_left _ _) le_rfl le_rfl
      (fun _ => g+1) (fun _ => u) (fun _ => c.k) (fun _ => hg) (fun _ => by omega)
      (fun _ => le_rfl) ?_ ?_ (by omega) (by omega)
    · intro j
      fin_cases j
      · exact ⟨g₁,u₁,(base 0).leap⟩
      exact ⟨g₂,u₂,(base 1).leap⟩
    simpa using (weight_nested pu).trans_le le
  -- A deleted vertex is reached from both sides, so each loses a jump.
  obtain ⟨k₁,k₂⟩ := fall.leap a R.press (R.act 0) (R.act 1) f₁ f₂ r₁ r₂ e k D₁ l z y₁ y₂ B
    hk (by omega) (by omega) (by omega) room cut o part cross held.leap
  have u₁ := part.first.nested R.press cut o room spare (by omega) held.nested
  have u₂ := part.second.nested R.press cut o room spare (by omega) held.nested
  refine x.advance R (by omega) (by omega) (le_max_left _ _) le_rfl le_rfl
    (fun _ => g+1) (fun _ => u+1) (fun _ => k) (fun _ => hg) (fun _ => hu)
    (fun _ => by omega) ?_ ?_ (by omega) (by omega)
  · intro j
    fin_cases j
    · exact ⟨g₁,u₁,k₁⟩
    exact ⟨g₂,u₂,k₂⟩
  simpa using (weight_leap pu).trans_le le

#print axioms Loaded.active
#print axioms Stage.advance
#print axioms advances

end GNRS.Tiles
