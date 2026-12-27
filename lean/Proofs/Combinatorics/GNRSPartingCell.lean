module

public import Proofs.Combinatorics.GNRSPartingDeep
public import Proofs.Combinatorics.GNRSSurgeryShapeHalves

/-!
# One cell beside a separator

Let A be the side of the separator X which contains the outer part of
ring j. The live part A of the common society is a protected cell. It
uses the rows of the ring from row r+1 on and has the same bare rim.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V]
variable {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V} {i : Fin q}
  {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ n₁ d₁ : ℕ}

namespace Twin
variable (tw : Twin a A h g W K ℓ n₁ d₁) (j : Fin 2) (X C I : Set V) (r s : ℕ)

/-- All facts about one of the two cells, at rows r+1 to r+1+s.
The set I is the core of the cut at row r. -/
structure Cell where
  act : Active tw.E₂ C (Z ∪ W ∪ X) (tw.r j) (tw.cols j) s
  near : act.L = ((tw.act j).U.wheel (r+1)).rim
  place : Inside a act (tw.col j) (tw.base j+(r+1)) e (pressed E T W K) K g
  blocks : ∀ i < s, ∀ x,
    nodes ((a.U.wheel (tw.base j+(r+1)+i)).block (tw.col j x)) ⊆ nodes (act.U.wheel i).rim
  off : Disjoint X (nodes (tw.r j))
  clear : ∀ x, Disjoint X (a.U.privatePath (tw.base j+(r+1)+1) e (tw.col j x))
  /-- Every live path to row r gives an entry to the new near rim. -/
  entry : ∀ y u, (y ∈ I → y ∈ ((tw.act j).U.wheel r).rim) → u ∈ ((tw.act j).U.wheel r).rim → Via tw.E₂ C y u →
    ∃ w ∈ nodes act.L, ∃ Q ⊆ C, (tw.E₂.induce Q).Connected ∧ y ∈ Q ∧ w ∈ Q ∧
      Q ∩ act.K ⊆ nodes act.L

variable {tw j X C r s}

/-- Construct the cell from the side C of the separator. -/
theorem cell {D₀ : Column.Rotation (tw.act j).P}
    {l : Halo (internal tw.E₂ tw.T₂) (Z ∪ W) (tw.act j).K (nodes (tw.act j).L) D₀
      ((tw.act j).U.wheel r).rim}
    (v : Oriented (tw.act j).U r l) (hr : 1 ≤ r) (hs : 1 ≤ s) (room : r+1+s < tw.deep j)
    (paid : X ⊆ tw.T₂) (out : Disjoint X l.core) (keep : l.core ⊆ C) (sub : C ⊆ tw.T₂)
    (live : Disjoint C (Z ∪ W ∪ X)) : Nonempty (tw.Cell j X C l.core r s) := by
  have inside := (tw.place j).room
  obtain ⟨D',b⟩ := (tw.act j).cuts
  obtain ⟨k,o⟩ := b.nest.orient (r+1) (by omega) (by omega)
  have low := (tw.act j).core_mono b o v hr (by omega) (by omega)
  have ring := (b.layer (r+1) (by omega) (by omega) k).1
  obtain ⟨a',t⟩ := (tw.act j).crop b o (by omega) hs room.le ((tw.act j).U.wheel 0).count
    (f := id) (E' := tw.E₂) (C := C) (Z' := Z ∪ W ∪ X)
    ⟨⟨0,by have := ((tw.act j).U.wheel 0).count; omega⟩,fun x y lt => by
      have z (x : Fin (tw.cols j)) :
          clock ⟨0,by have := ((tw.act j).U.wheel 0).count; omega⟩ x = x.val :=
        ite_eq_left (Nat.zero_le x.val)
      simp only [Function.comp_apply,id_eq,z]
      exact lt⟩
    (low.trans keep) sub Set.subset_union_left (live.mono_left (low.trans keep))
    fun _ _ _ _ => Iff.rfl
  obtain ⟨w,blocks⟩ := (tw.place j).crop b o (by omega) room t (tw.place j).order sub
    (fun _ _ _ _ => Iff.rfl)
    fun i hi x _ hz => ((tw.act j).U.wheel i).sub x (tw.blocks j i hi x hz)
  refine ⟨⟨a',t.near,w,blocks,?_,?_,?_⟩⟩
  · exact out.mono_right (ring.swap.inside.trans low)
  · intro x
    have tail := (tw.place j).tail r hr (by omega) D₀ l v x
    refine Set.disjoint_left.mpr fun z hz hp => ?_
    exact Set.disjoint_left.mp tail (private_mono a.U (by omega) _ hp)
      ⟨paid hz,Set.disjoint_left.mp out hz⟩
  intro y u far hu p
  obtain ⟨w,hw,q⟩ := (tw.act j).one_row v hr (by omega) keep hu
  have no : y ∉ k.core := by
    intro m
    exact Set.disjoint_left.mp ((tw.act j).core_free o (by omega)) m (far (low m))
  rw [t.near,t.ring]
  exact (tw.act j).first_rim (live.mono_right Set.subset_union_left) sub no hw (p.trans q)
end Twin
end GNRS.Tiles
