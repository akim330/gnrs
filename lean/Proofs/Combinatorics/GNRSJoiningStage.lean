module

public import Proofs.Combinatorics.GNRSJoiningSystem
public import Proofs.Combinatorics.GNRSJoiningChild
public import Proofs.Combinatorics.GNRSJoiningPattern
public import Proofs.Combinatorics.GNRSJoiningTie

/-!
# The joining stage

Many paths join the two rings left by a planar strip. A second strip
between the rings adds a handle or a crosscap. The two rings are replaced
by a single ring around the second strip. This is the first outcome of a
surgery step, with the surface parameter increased by two.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc List Column Depth Depth.Surface Round Flat Steiner Bend Strip Function
  Flat.ThreeCuts.Second Flat.Channel.Fan
open Depth.Surface.System (revise)

universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m n d t : ℕ}
  {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V} {i : Fin q}
  {A : Surface S (Set.range f) m} {a : Active (net i) (cell i) Z (f i) n d}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {ℓ N M : ℕ} {tw : Twin a A h g W K ℓ N M} {D₀ : Column.Rotation (tw.act 0).P}
  {D₁ : Column.Rotation (tw.act 1).P} {r c₁ q₁ k w₀ : ℕ} {b : tw.Cut 0 D₀ r c₁ q₁}
  {b' : tw.Cut 1 D₁ r c₁ q₁} {σ : b.Second b' k w₀} {w δ : ℕ}

/-- One successor from the state after the second strip. -/
theorem Tie.one (o : Tie tw σ w δ) {κ s w₁ n' d' : ℕ}
    (st : Setting t s 0 0 G S Z A cell net i a h g W K H)
    (u₀ : (tw.act 0).Cuts D₀) (u₁ : (tw.act 1).Cuts D₁) (le : κ ≤ ℓ) (many : o.x+κ+3 ≤ o.y)
    (few : W.ncard ≤ w₁) (wide : n' ≤ w) (deep : d' ≤ δ) :
    One t κ s G S Z f cell net i m (w₁+w₀) n' d' a := by
  have live : ∀ ⦃x y⦄, (pressed (net i) (cell i) W K).Adj x y → x ∉ Z ∪ W := by
    intro x y e
    have := st.base.faith i x (by rw [update_self]; exact e.2.1) y
      (by rw [update_self]; exact e.2.2) (by rwa [update_self])
    exact this.2.1
  have ed : e ≤ d := by have := st.spare; omega
  have tr : Shrink (pressed (net i) (cell i) W K) K o.paid (Paired.held K σ) :=
    (tw.joint live).shrink σ
  obtain ⟨H',B,old,off,sys,faith,supp,no,back,meet,clean⟩ := o.system st.base live u₀ u₁
  refine ⟨m+2,.inr rfl,{
    H := H'
    S' := o.shore
    W := W ∪ o.paid
    K := Paired.held K σ
    F := pressed (pressed (net i) (cell i) W K) K o.paid (Paired.held K σ)
    press := tw.trim.twice tr
    r := fun _ => o.bare
    block := fun _ => o.cell
    fresh := fun _ => o.net
    surf := B
    cols := fun _ => w
    deep := fun _ => δ
    act := fun _ => o.active meet clean
    old := old
    small := (Set.ncard_union_le _ _).trans (Nat.add_le_add few
      ((Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans σ.small))
    wide := fun _ => wide
    depth := fun _ => deep
    clean := off
    sys := sys
    faith := faith
    supp := supp
    no := no
    back := back },tw.col 0 ∘ o.col,tw.base 0+(r+c₁),e,D,g,st.spare,st.cuts,st.second,?_⟩
  exact ⟨o.inside st.second ed live meet clean,
    o.pattern le st.cuts st.second ed live tr many⟩

/-- The two rings are joined by a second strip. This gives a crosscap or
a handle. -/
theorem joining {t κ ℓ s : ℕ} (le : κ ≤ ℓ) : Joining.{u} t κ ℓ s := by
  intro n' d'
  obtain ⟨p,r,c₁,q₁,n₁,d₁,w₁,k,hp,pr,hc,build⟩ :=
    Twin.tie.{u} t (n'+4) κ (d'+1) (by omega) (by omega)
  refine ⟨p,r,c₁,q₁,n₁,d₁,w₁,hp,pr,hc,?_⟩
  intro V _ G H S Z W K q m f cell net A i n d c e w N M a D h g tw D₀ D₁ b b' x y u₀ u₁
    wide deep few st hx hy link
  obtain ⟨σ,o,many⟩ := build tw D₀ D₁ b b' x y wide deep st.base hx hy link
  exact o.one st u₀ u₁ le many few (by omega) (by omega)
end GNRS.Tiles
