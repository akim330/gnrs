module

public import Proofs.Combinatorics.GNRSClosingExitArms

/-!
# The two flanks and the crossover

On each side the region Q consists of the lift of the cell beyond its
cut, the columns still in use, and the branches leading to the exits.
It misses the connecting set J. After the cut is deleted, a connected
set of the smaller cell which meets Q lies beyond the cut, so its lift
stays in Q.

Any two exits on opposite sides are joined by J and two edges.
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

namespace Fans
variable {v : Rooms tw X n₂ d₂} {r k : ℕ} (F : Fans v r k) {J : Set V}
  (far : ∀ B ⊆ K, Disjoint B (insert F.z (F.N 0 ∪ F.N 1)) → Disjoint J (tw.trim.press.lift B))
  (into : ∀ j, F.N j ⊆ J)

include far into in
/-- The region and the exits on one side. -/
theorem side (ed : e ≤ d) (hr : 1 ≤ r) (room : ∀ j, r < v.deep j) (j : Fin 2) :
    ∃ Q O : Set V, Q ⊆ v.land j ∧ Disjoint J Q ∧ O ⊆ Q ∧
      (∀ p ∈ O, p ∉ Set.range (a.U.stop (e-1)) ∧ ∃ y ∈ J, (internal E T).Adj p y) ∧
      (∀ x, a.U.privatePath (v.base j+r+1) e (tw.col j (v.pick j x)) ⊆ Q) ∧
      (∀ B ⊆ v.C j \ F.Y j, ((internal tw.E₂ (v.C j \ F.Y j)).induce B).Connected →
        (B ∩ Q).Nonempty → tw.trim.press.lift B ⊆ Q) ∧
      Grid.Linkage ((internal E T).induce Q)
        (Subtype.val ⁻¹' Set.range (a.U.stop (e-1) ∘ (tw.col j ∘ v.pick j)))
        (Subtype.val ⁻¹' O) k := by
  have wide := (v.place j).room
  have less := room j
  choose x P p gate sub miss conn first last off next using F.branch far into ed hr room j
  let R := v.C j \ F.N j
  have rk : R ⊆ K := Set.sdiff_subset.trans (v.cell_kept j)
  -- The part beyond the cut misses both near sides and z.
  have rest : Disjoint R (insert F.z (F.N 0 ∪ F.N 1)) := by
    have one (l : Fin 2) : Disjoint R (F.N l) := by
      by_cases eq : j = l
      · subst eq
        exact Set.disjoint_sdiff_left
      exact (v.rooms_apart eq).mono Set.sdiff_subset (F.near_cell l)
    exact Set.disjoint_insert_right.mpr
      ⟨fun m => F.z_out j m.1,Set.disjoint_union_right.mpr ⟨one 0,one 1⟩⟩
  have inner (t : Fin k) : F.arm j t ⊆ v.C j := fun _ m => (((F.ex j).arms t).1 m).1
  have shift (y : Fin (v.cols j)) := private_mono a.U
    (show v.base j+1 ≤ v.base j+r by omega) (e := e) (tw.col j (v.pick j y))
  have later (y : Fin (v.cols j)) := private_mono a.U
    (show v.base j+r ≤ v.base j+r+1 by omega) (e := e) (tw.col j (v.pick j y))
  let Q := tw.trim.press.lift R ∪
    (⋃ y, a.U.privatePath (v.base j+r+1) e (tw.col j (v.pick j y))) ∪ ⋃ t, P t
  have away : Disjoint J Q := by
    refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨far R rk rest,Set.disjoint_iUnion_right.mpr fun y => ?_⟩,
      Set.disjoint_iUnion_right.mpr miss⟩
    exact (F.column_far far ed hr room j y).mono_right (later y)
  refine ⟨Q,Set.range p,?_,away,?_,?_,?_,?_,?_⟩
  · refine Set.union_subset (Set.union_subset ?_ ?_) (Set.iUnion_subset fun t => ?_)
    · exact (tw.trim.press.mono _ _ Set.sdiff_subset (v.cell_kept j)).trans Set.subset_union_left
    · refine Set.iUnion_subset fun y b m => .inr (Set.mem_iUnion.mpr ⟨y,?_⟩)
      exact shift y (later y m)
    refine (sub t).trans (Set.union_subset_union
      (tw.trim.press.mono _ _ (inner t) (v.cell_kept j)) fun b m => ?_)
    exact Set.mem_iUnion.mpr ⟨x t,shift _ m⟩
  · rintro _ ⟨t,rfl⟩
    exact .inr (Set.mem_iUnion.mpr ⟨t,last t⟩)
  · rintro _ ⟨t,rfl⟩
    exact ⟨off t,next t⟩
  · exact fun y b m => .inl (.inr (Set.mem_iUnion.mpr ⟨y,m⟩))
  · -- No edge leaves the open near side, so a set meeting Q stays beyond the cut.
    rintro B hB cB ⟨b,hb,hQ⟩
    have out : b ∉ F.N j := fun m => Set.disjoint_left.mp away (into j m) hQ
    have all : B ⊆ (F.N j)ᶜ := stay cB hb out fun s _ hs t ht ad ht' =>
      hs ((F.ex j).closed t ⟨ht',(hB ht).2⟩ s ad.2.1.1 ⟨ad.1.symm,ad.2.2.1,ad.2.1.1⟩)
    have beyond : B ⊆ R := fun s m => ⟨(hB m).1,all m⟩
    exact (tw.trim.press.mono _ _ beyond rk).trans fun _ m => .inl (.inl m)
  refine linkage_sets P (fun t _ m => .inr (Set.mem_iUnion.mpr ⟨t,m⟩)) conn ?_
    (fun t => a.U.stop (e-1) (tw.col j (v.pick j (x t)))) p (fun t => ⟨first t,x t,rfl⟩)
    fun t => ⟨last t,t,rfl⟩
  -- Different arms use different gates, columns and lifts.
  have distinct {s t : Fin k} (ne : s ≠ t) : x s ≠ x t := by
    intro eq
    have hs := gate s
    rw [eq] at hs
    exact Set.disjoint_left.mp ((F.ex j).apart s t ne) hs (gate t)
  have cross {s t : Fin k} (ne : s ≠ t) : Disjoint (tw.trim.press.lift (F.arm j s))
      (a.U.privatePath (v.base j+r) e (tw.col j (v.pick j (x t)))) := by
    refine tw.trim.press.miss ((inner s).trans (v.cell_kept j))
      ((shift _).trans ((v.place j).columns _)) (Set.disjoint_left.mpr fun b hb hc => ?_)
    rcases (((F.ex j).arms s).1 hb).2 with m | ⟨y,rfl⟩
    · exact Set.disjoint_left.mp ((v.place j).tail r hr less _ _ (F.cut.side j) (x t)) hc
        ⟨inner s hb,m⟩
    -- A gate of the cell lies on the column of the same index only.
    rw [(v.place j).gate hr less y] at hc
    have same : y = x t := by
      by_contra no
      have diff : tw.col j (v.pick j y) ≠ tw.col j (v.pick j (x t)) :=
        fun eq => no ((v.place j).injective eq)
      exact Set.disjoint_left.mp (private_apart a.U (b := v.base j+r) (c := v.base j+r)
        (by omega) ed diff) (private_first a.U (by omega) (by omega) ed _) hc
    exact Set.disjoint_left.mp ((F.ex j).apart s t ne) hb (same ▸ gate t)
  intro s t ne
  refine (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,cross ne⟩,
    Set.disjoint_union_right.mpr ⟨(cross ne.symm).symm,?_⟩⟩).mono (sub s) (sub t)
  · exact tw.trim.press.apart _ ((inner s).trans (v.cell_kept j)) _
      ((inner t).trans (v.cell_kept j)) ((F.ex j).apart s t ne)
  exact private_apart a.U (by omega) ed fun eq => distinct ne ((v.place j).injective eq)

end Fans
end GNRS.Tiles
