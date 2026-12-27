module

public import Proofs.Combinatorics.GNRSClosingExitCut
public import Proofs.Combinatorics.GNRSClosingExitPrune

/-!
# The connecting set through the deleted vertex

`Fans` collects the cuts found around the two neighbours of a deleted
vertex z. The two near sides are joined through z to one connected set
of the old graph. If z belongs to the strip deletions W, its edges to
both sides are genuine. If z belongs to the separator X, it is a kept
vertex of the first compression, and its edges may need dropped pieces.
Then the whole set is lifted at once.

In both cases the connecting set misses the lift of every kept set
disjoint from the near sides and z.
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
  {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ}

/-- A deleted vertex z with a neighbour in each cell, and a cut of order
k around each neighbour, strictly inside row r. -/
structure Fans (v : Rooms tw X n₂ d₂) (r k : ℕ) where
  z : V
  mem : z ∈ W ∪ X
  y : Fin 2 → V
  touch : ∀ j, (internal E T ⊔ pressed E T W K).Adj z (y j)
  Y : Fin 2 → Set V
  cut : Rooms.Prune v r Y
  N : Fin 2 → Set V
  w : Fin 2 → Fin k → V
  arm : Fin 2 → Fin k → Set V
  ex : ∀ j, Exits (v.act j) (cut.l j) (y j) k (N j) (Y j) (w j) (arm j)

namespace Fans
variable {v : Rooms tw X n₂ d₂} {r k : ℕ} (F : Fans v r k)

theorem near_cell (j : Fin 2) : F.N j ⊆ v.C j := fun _ m => ((F.ex j).inside m).1

theorem near_society (j : Fin 2) : F.N j ⊆ tw.T₂ := fun _ m => (v.sub j (F.near_cell j m)).1

theorem near_kept (j : Fin 2) : F.N j ⊆ K := (F.near_society j).trans tw.society_kept

theorem near_pressed (j : Fin 2) : ((pressed E T W K).induce (F.N j)).Connected :=
  (F.ex j).conn.mono fun _ _ e => (v.place j).edges e

theorem z_cell : F.z ∈ T := F.mem.elim (fun m => tw.trim.paid m)
  fun m => tw.trim.sub (tw.society_kept (v.paid m))

/-- The deleted vertex lies in no cell. -/
theorem z_out (j : Fin 2) : F.z ∉ v.C j := fun m => F.mem.elim
  (fun w => Set.disjoint_left.mp tw.trim.off (tw.society_kept (v.sub j m).1) w) (v.sub j m).2

/-- Everything needed about the connecting set. -/
theorem near : ∃ J : Set V, ((internal E T).induce J).Connected ∧ F.z ∈ J ∧
    (∀ j, F.N j ⊆ J) ∧ J ⊆ g.coreᶜ ∧
    (∀ B ⊆ K, Disjoint B (insert F.z (F.N 0 ∪ F.N 1)) → Disjoint J (tw.trim.press.lift B)) ∧
    ∀ p ∈ tw.rungs, Disjoint (tw.arm p) J := by
  have soc : F.N 0 ∪ F.N 1 ⊆ tw.T₂ := Set.union_subset (F.near_society 0) (F.near_society 1)
  have under := (tw.place 0).under
  -- Lifts of parts of the common society stay strictly inside row e.
  have deep {B : Set V} (hB : B ⊆ tw.T₂) : tw.trim.press.lift B ⊆ g.coreᶜ := by
    intro x m
    rcases tw.trim.press.extra B (hB.trans tw.society_kept) m with b | b
    · exact under (.inl (hB b))
    exact under (.inr b.1)
  by_cases kept : F.z ∈ K
  · -- z was deleted with the separator.
    have hz : F.z ∈ tw.T₂ :=
      v.paid (F.mem.resolve_left fun w => Set.disjoint_left.mp tw.trim.off kept w)
    have all : insert F.z (F.N 0 ∪ F.N 1) ⊆ tw.T₂ := Set.insert_subset hz soc
    have hk := all.trans tw.society_kept
    have ad (j) : (pressed E T W K).Adj F.z (F.y j) := (F.touch j).elim
      (fun e => tw.trim.edge kept (F.near_kept j (F.ex j).root) e.1) id
    have part (j) : ((pressed E T W K).induce (insert F.z (F.N j))).Connected :=
      insert_connected (F.near_pressed j) (F.ex j).root (ad j)
    have conn : ((pressed E T W K).induce (insert F.z (F.N 0 ∪ F.N 1))).Connected := by
      rw [Set.insert_union_distrib]
      exact induce_union_connected (part 0).preconnected (part 1).preconnected
        ⟨F.z,.inl rfl,.inl rfl⟩
    have keep := tw.trim.press.keep _ hk
    refine ⟨tw.trim.press.lift (insert F.z (F.N 0 ∪ F.N 1)),tw.trim.press.conn _ hk conn,
      keep (.inl rfl),?_,deep all,fun B hB dis => tw.trim.press.apart _ hk _ hB dis.symm,
      fun p hp => (tw.aside 0).cell p hp _ all⟩
    refine Fin.forall_fin_two.mpr ⟨fun x m => keep (.inr (.inl m)),fun x m => keep (.inr (.inr m))⟩
  -- z was deleted with the strip, so its edges are genuine.
  have hw : F.z ∈ W := F.mem.resolve_right fun x => kept (tw.society_kept (v.paid x))
  have ad (j) : (internal E T).Adj F.z (F.y j) := (F.touch j).resolve_right fun e => kept e.2.1
  have keep (j) := tw.trim.press.keep _ (F.near_kept j)
  have part (j) : ((internal E T).induce (insert F.z (tw.trim.press.lift (F.N j)))).Connected :=
    insert_connected (tw.trim.press.conn _ (F.near_kept j) (F.near_pressed j))
      (keep j (F.ex j).root) (ad j)
  refine ⟨insert F.z (tw.trim.press.lift (F.N 0)) ∪ insert F.z (tw.trim.press.lift (F.N 1)),
    induce_union_connected (part 0).preconnected (part 1).preconnected ⟨F.z,.inl rfl,.inl rfl⟩,
    .inl (.inl rfl),?_,?_,?_,?_⟩
  · exact Fin.forall_fin_two.mpr
      ⟨fun x m => .inl (.inr (keep 0 m)),fun x m => .inr (.inr (keep 1 m))⟩
  · have hz : F.z ∈ g.coreᶜ := under (.inr ⟨F.z_cell,kept⟩)
    exact Set.union_subset (Set.insert_subset hz (deep (F.near_society 0)))
      (Set.insert_subset hz (deep (F.near_society 1)))
  · intro B hB dis
    have hz : F.z ∉ tw.trim.press.lift B :=
      fun m => Set.disjoint_left.mp (tw.trim.press.free hB) m hw
    have off (j) (s : F.N j ⊆ insert F.z (F.N 0 ∪ F.N 1)) :
        Disjoint (tw.trim.press.lift (F.N j)) (tw.trim.press.lift B) :=
      tw.trim.press.apart _ (F.near_kept j) _ hB (dis.mono_right s).symm
    exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_insert_left.mpr ⟨hz,off 0 fun x m => .inr (.inl m)⟩,
        Set.disjoint_insert_left.mpr ⟨hz,off 1 fun x m => .inr (.inr m)⟩⟩
  intro p hp
  have hz : F.z ∉ tw.arm p := fun m => Set.disjoint_left.mp (tw.free p hp) m hw
  exact Set.disjoint_union_right.mpr
    ⟨Set.disjoint_insert_right.mpr ⟨hz,(tw.aside 0).cell p hp _ (F.near_society 0)⟩,
      Set.disjoint_insert_right.mpr ⟨hz,(tw.aside 0).cell p hp _ (F.near_society 1)⟩⟩

end Fans
end GNRS.Tiles
