import Proofs.Combinatorics.GNRSClosingExitFlank
import Proofs.Combinatorics.GNRSLiftBridge

/-!
# Closing with a deleted vertex

Assume that at least one vertex was deleted. Then some deleted vertex z
is attached to both cells. Find a cut of order max k 1 around its
neighbour on each side, delete both cuts, and drop the rows used for the
search. The result is the second outcome of the surgery step, with a
crossover through z.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip Function
open Depth.Surface.System

universe u
variable {V : Type u} [Fintype V]

section Local
variable {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V} {i : Fin q}
  {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ n₁ d₁ : ℕ}
  {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ}

/-- The cuts exist around the two neighbours given by the entry. -/
theorem Halves.fans (v : Halves tw X n₂ d₂) (some : W ∪ X ≠ ∅)
    (live : ∀ j, ∀ ⦃x y⦄, (internal tw.E₂ (v.C j)).Adj x y → x ∉ Z ∪ W ∪ X) {k : ℕ}
    (hk : 1 ≤ k) (wide : k < n₂) (room : k+3 < d₂) : Nonempty (Fans v.rooms (k+3) k) := by
  obtain ⟨z,hz,both⟩ := v.entry.resolve_left some
  choose y hy touch u hu Q hQ conn yQ uQ off using both
  have out (j : Fin 2) : z ∉ v.C j := fun m => hz.elim
    (fun w => Set.disjoint_left.mp tw.trim.off (tw.society_kept (v.sub j m).1) w) (v.sub j m).2
  have cut (j : Fin 2) : ∃ D, (v.act j).Cuts D := (v.act j).cuts
  choose D' cuts using cut
  have halo (j : Fin 2) := (cuts j).nest.orient (k+3) (by omega) (room.trans_le (v.depth j))
  choose l o using halo
  have found (j : Fin 2) := (v.act j).exits (cuts j) (o j) (live j) hk le_rfl
    (room.trans_le (v.depth j)) (wide.trans_le (v.many j)) (out j) (hy j)
    (by
      by_cases m : y j ∈ (v.act j).K
      · exact .inr (off j ⟨yQ j,m⟩)
      exact .inl m)
    ⟨u j,hu j,Q j,hQ j,(conn j).mono fun s t e => ⟨e,hQ j s.property,hQ j t.property⟩,
      yQ j,uQ j,off j⟩
  choose N Y w arm ex using found
  exact ⟨{ z := z, mem := hz, y := y, touch := touch, Y := Y
           cut := ⟨D',cuts,l,o,fun j x m => (ex j).inside ((ex j).cut m)⟩
           N := N, w := w, arm := arm, ex := ex }⟩

/-- The number of vertices in one cut. -/
theorem Fans.count {v : Rooms tw X n₂ d₂} {r k : ℕ} (F : Fans v r k) (j : Fin 2) :
    (F.Y j).ncard = k := by
  rw [← (F.ex j).starts,Set.ncard_range_of_injective (F.ex j).inj,Nat.card_fin]

end Local

variable {t : ℕ} {G H : SimpleGraph V} {S Z : Set V} {q m : ℕ} {f : Fin q → List V}
  {cell : Fin q → Set V} {net : Fin q → SimpleGraph V} {i : Fin q} {n d : ℕ}
  {a : Active (net i) (cell i) Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ n₁ d₁ : ℕ}
  {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ}

/-- The cell graphs have no edge at an exceptional vertex. -/
theorem Rooms.live (v : Rooms tw X n₂ d₂) (b : Base t G S Z A cell net i W K H) (j : Fin 2) :
    ∀ ⦃x y⦄, (internal tw.E₂ (v.C j)).Adj x y → x ∉ Z ∪ W ∪ X := by
  intro x y ad
  have ok := v.genuine b (index {i} 2 (.inr j)) x (by
    rw [Depth.Surface.System.add]; exact ad.2.1) y (by
    rw [Depth.Surface.System.add]; exact ad.2.2) (by
    rw [Depth.Surface.System.add]; exact ad.1)
  rw [Set.union_assoc]
  exact ok.2.1

/-- The crossover through the deleted vertex, for the system obtained by
deleting both cuts. -/
theorem Fans.crossover {v : Rooms tw X n₂ d₂} {r k p : ℕ} (F : Fans v r k)
    (b : Base t G S Z A cell net i W K H) (o : Oriented a.U e g) (ed : e ≤ d) (hr : 1 ≤ r)
    (hp : 1 ≤ p) (room : ∀ j, r+p < v.deep j) (four : 4 ≤ n₂) {w n' d' : ℕ}
    (small : (W ∪ (X ∪ (F.Y 0 ∪ F.Y 1))).ncard ≤ w) (wide : n' ≤ n₂) (long : d' ≤ p)
    {k' : ℕ} (less : k' ≤ k) :
    let R := (F.cut.result ed hr hp room four).next b small wide long
    Crossover a R.press (R.act 0) (R.act 1) (tw.col 0 ∘ v.pick 0) (tw.col 1 ∘ v.pick 1)
      (v.base 0 + r) (v.base 1 + r) e g tw.rungs tw.arm k' := by
  intro R
  have some (j : Fin 2) : r < v.deep j := by have := room j; omega
  have he : 1 ≤ e := by have := (v.place 0).room; omega
  obtain ⟨J,conn,_,into,inside,far,rungs⟩ := F.near
  obtain ⟨Q₁,O₁,s₁,m₁,q₁,x₁,c₁,l₁,k₁⟩ := F.side far into ed hr some 0
  obtain ⟨Q₂,O₂,s₂,m₂,q₂,x₂,c₂,l₂,k₂⟩ := F.side far into ed hr some 1
  have apart : Disjoint Q₁ Q₂ :=
    (v.land_apart ed fun j => hr.trans_lt (some j)).mono s₁ s₂
  have gates : Disjoint J (Set.range (a.U.stop (e-1))) := by
    apply Set.disjoint_left.mpr
    rintro _ m ⟨y,rfl⟩
    exact inside m (a.gate_core g he ed y)
  refine ⟨Q₁,O₁,Q₂,O₂,
    ⟨s₁.trans (v.land_region o ed 0),c₁,l₁,fun _ m => v.land_gate he ed 0 (s₁ m),q₁,
      linkage_less k₁ less Set.Subset.rfl⟩,
    ⟨s₂.trans (v.land_region o ed 1),c₂,l₂,fun _ m => v.land_gate he ed 1 (s₂ m),q₂,
      linkage_less k₂ less Set.Subset.rfl⟩,apart,?_,?_⟩
  · exact fun p hp => Set.disjoint_union_right.mpr
      ⟨(v.land_rungs 0 hp).mono_right s₁,(v.land_rungs 1 hp).mono_right s₂⟩
  intro w₁ h₁ w₂ h₂
  obtain ⟨g₁,y₁,j₁,e₁⟩ := x₁ w₁ h₁
  obtain ⟨g₂,y₂,j₂,e₂⟩ := x₂ w₂ h₂
  refine ⟨insert w₁ (insert w₂ J),?_,?_,.inl rfl,.inr (.inl rfl),?_,?_,?_,?_⟩
  · exact Set.insert_subset (v.land_region o ed 0 (s₁ (q₁ h₁)))
      (Set.insert_subset (v.land_region o ed 1 (s₂ (q₂ h₂))) fun _ m => .inl (inside m))
  · exact insert_connected (insert_connected conn j₂ e₂) (.inr j₁) e₁
  · rintro x ⟨rfl | rfl | m,hx⟩
    · rfl
    · exact (Set.disjoint_left.mp apart hx (q₂ h₂)).elim
    exact (Set.disjoint_left.mp m₁ m hx).elim
  · rintro x ⟨rfl | rfl | m,hx⟩
    · exact (Set.disjoint_left.mp apart (q₁ h₁) hx).elim
    · rfl
    exact (Set.disjoint_left.mp m₂ m hx).elim
  · exact Set.disjoint_insert_left.mpr ⟨g₁,Set.disjoint_insert_left.mpr ⟨g₂,gates⟩⟩
  intro p hp
  exact Set.disjoint_insert_left.mpr
    ⟨fun m => Set.disjoint_left.mp (v.land_rungs 0 hp) m (s₁ (q₁ h₁)),
      Set.disjoint_insert_left.mpr
        ⟨fun m => Set.disjoint_left.mp (v.land_rungs 1 hp) m (s₂ (q₂ h₂)),(rungs p hp).symm⟩⟩

/-- S7 when at least one vertex has been deleted. -/
theorem closing_exit (v : Halves tw X n₂ d₂) (some : W ∪ X ≠ ∅) {s k w n' d' : ℕ}
    (st : Setting t s 0 0 G S Z A cell net i a h g W K H) (small : (W ∪ X).ncard ≤ w)
    (wide : max n' (max k 1 + 4) ≤ n₂) (long : max k 1 + 3 + max d' 2 < d₂) :
    Two t ℓ k s G S Z f cell net i m (w + 2 * max k 1) n' d' a := by
  have ed : e ≤ d := by have := st.spare; omega
  obtain ⟨F⟩ := v.fans some (fun j => v.rooms.live st.base j) (k := max k 1)
    (le_max_right _ _) (by omega) (by omega)
  have total : (W ∪ (X ∪ (F.Y 0 ∪ F.Y 1))).ncard ≤ w + 2 * max k 1 := by
    rw [← Set.union_assoc]
    have h₁ := Set.ncard_union_le (W ∪ X) (F.Y 0 ∪ F.Y 1)
    have h₂ := Set.ncard_union_le (F.Y 0) (F.Y 1)
    rw [F.count,F.count] at h₂
    omega
  have room (j : Fin 2) : max k 1 + 3 + max d' 2 < v.rooms.deep j := long.trans_le (v.depth j)
  have he : 1 ≤ e := by have := (v.place 0).room; omega
  exact ⟨(F.cut.result ed (by omega) (by omega) room (by omega)).next st.base total
      (by omega) (le_max_left _ _),_,_,_,_,e,D,g,tw.v,_,_,tw.arm,st.spare,st.cuts,st.second,
    (F.cut.result ed (by omega) (by omega) room (by omega)).parted st.base he ed total
      (by omega) (le_max_left _ _) (le_max_right _ _),
    .inr (F.crossover st.base st.second ed (by omega) (by omega) room (by omega) total
      (by omega) (le_max_left _ _) (le_max_left _ _))⟩

#print axioms Halves.fans
#print axioms Rooms.live
#print axioms Fans.crossover
#print axioms closing_exit
end GNRS.Tiles
