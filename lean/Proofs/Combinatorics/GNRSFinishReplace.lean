import Proofs.Combinatorics.GNRSFinishStage
import Proofs.Combinatorics.GNRSFinishTransport
import Proofs.Combinatorics.GNRSSurgeryTarget

/-!
# Replacing one cell in a stage

After a surgery at cell i the new cells receive new bounds. Every other
cell is unchanged and disjoint from the deleted vertices, so its bounds
remain valid. If the new cells together weigh less than cell i did, the
new system is a stage of smaller total weight.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend
open Depth.Surface.System

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {S T Z W : Set V} {M : List V}
  {N D N₁ D₁ τ σ t q γ γ' b m' w n' d' n d : ℕ} {c : Bounds}

theorem Active.Held.widen {a : Active E T Z M n d} {g u k : ℕ} (h : a.Held c g u k)
    (off : Disjoint T W) : (a.widen off).Held c g u k :=
  ⟨h.thick.widen off,h.nested.widen off,h.leap.widen off⟩

/-- Deleting vertices elsewhere does not affect a loaded cell. -/
theorem Loaded.widen (h : Loaded c E T Z M N D τ) (off : Disjoint T W) :
    Loaded c E T (Z ∪ W) M N D τ := by
  obtain ⟨n,d,hn,hd,a,g,u,k,x,y,z,held,le⟩ := h
  exact ⟨n,d,hn,hd,a.widen off,g,u,k,x,y,z,held.widen off,le⟩

omit [Fintype V] in
/-- The total of a revised list of numbers. The value at i is removed
and the new values are added. -/
theorem revised_total (load : Fin q → ℕ) (i : Fin q) (ω : Fin b → ℕ) :
    ∑ j, revise {i} load ω j + load i = ∑ j, load j + ∑ j, ω j := by
  have old : ∑ j : ↥({i} : Set (Fin q))ᶜ, load j + load i = ∑ j, load j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    symm
    apply Finset.sum_subtype
    intro j
    simp
  have eq : ∑ j, revise {i} load ω j =
      ∑ j : ↥({i} : Set (Fin q))ᶜ, load j + ∑ j, ω j := by
    rw [← (index {i} b).sum_comp,Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => Depth.Surface.System.old j
    exact Finset.sum_congr rfl fun j _ => Depth.Surface.System.add j
  omega

/-- The new stage. The numbers ω j bound the weights of the new cells. -/
theorem Stage.replace (x : Stage c t G S Z q γ N₁ D₁ σ) {i : Fin q}
    (R : Successor t G S Z x.f x.cell x.net i b m' w n' d')
    (hN : N ≤ N₁) (hD : D ≤ D₁) (ω : Fin b → ℕ)
    (new : ∀ j, Loaded c (R.fresh j) (R.block j) (Z ∪ R.W) (R.r j) N D (ω j))
    (less : ∑ j, ω j < x.load i)
    (euler : m' = γ' + (q - ({i} : Set (Fin q)).ncard + b)) :
    0 < σ ∧ Nonempty (Stage c t R.H R.S' (Z ∪ R.W)
      (q - ({i} : Set (Fin q)).ncard + b) γ' N D (σ-1)) := by
  have sum := revised_total x.load i ω
  have old := x.total
  have single : x.load i ≤ ∑ j, x.load j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨by omega,⟨{
    f := _, cell := _, net := _, m := m', euler := euler, surf := R.surf, sys := R.sys
    faith := R.faith, no := R.no, supp := R.supp, clean := R.clean
    load := revise {i} x.load ω
    total := by omega
    cells := ?_ }⟩⟩
  intro s
  obtain ⟨j | j,rfl⟩ := (index {i} b).surjective s
  · rw [Depth.Surface.System.old,Depth.Surface.System.old,Depth.Surface.System.old,
      Depth.Surface.System.old]
    -- A different cell does not meet the deleted vertices.
    have off : Disjoint (x.cell j) R.W :=
      (x.sys.apart j i j.property).mono_right R.press.paid
    exact ((x.cells j).mono hN hD le_rfl).widen off
  rw [Depth.Surface.System.add,Depth.Surface.System.add,Depth.Surface.System.add,
    Depth.Surface.System.add]
  exact new j

/-- A new cell excludes the same biclique, which gives the largest
bounds. Each of the three may be replaced by a better one. -/
theorem Successor.held {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
    {i : Fin q} (R : Successor t G S Z f cell net i b m' w n' d') (v : c.Valid t) (j : Fin b) :
    (R.act j).Held c c.g c.u c.k := by
  have ok := R.faith.narrow (index {i} b (.inr j))
  rw [Depth.Surface.System.add,Depth.Surface.System.add] at ok
  exact (R.act j).held v ok R.no

#print axioms Active.Held.widen
#print axioms Loaded.widen
#print axioms revised_total
#print axioms Stage.replace
#print axioms Successor.held

end GNRS.Tiles
