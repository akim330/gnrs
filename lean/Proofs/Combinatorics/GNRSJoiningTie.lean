import Proofs.Combinatorics.GNRSJoiningState
import Proofs.Combinatorics.GNRSJoiningNarrow

/-!
# Choosing the second strip and the ring around it

Many paths between the gates of two rings give a second strip. This file
fixes the constants and makes all choices recorded in `Tie`. Two bars of
the strip are chosen near its ends, with κ bars strictly between the two
spare ones. The columns of the strip lie in one half of the first ring,
so the other half contains w consecutive free columns for the new ring.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc List Column Depth Depth.Surface Round Flat Steiner Bend Strip Function
  Flat.ThreeCuts.Second Flat.Channel Flat.Channel.Fan

universe u

/-- The common society of the two rings has no large biclique, since each
of its edges is an edge of the whole graph. -/
theorem Twin.common_no {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V}
    {q m n d c e t N M ℓ : ℕ} {f : Fin q → List V} {cell : Fin q → Set V}
    {net : Fin q → SimpleGraph V} {A : Surface S (Set.range f) m} {i : Fin q}
    {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
    {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
    {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    (tw : Twin a A h g W K ℓ N M) (base : Base t G S Z A cell net i W K H) :
    NoBiclique (internal tw.E₂ tw.T₂) (Z ∪ W) t := by
  have le : internal tw.E₂ tw.T₂ ≤ H := by
    intro x y s
    have hx : x ∈ K := (tw.place 0).sub s.2.1
    have hy : y ∈ K := (tw.place 0).sub s.2.2
    refine (base.faith i x (by rwa [update_self]) y (by rwa [update_self]) ?_).1
    rw [update_self]
    exact (tw.place 0).edges s
  exact fun m => base.no (m.injective_map id injective_id fun _ _ s => le s)

/-- If a strip uses columns of one half only, the other half contains a
window of w consecutive columns. In the order read from o the window comes
after the column y and before the column x. -/
theorem free_window {n w j : ℕ} (big : 2*w ≤ n) {f : Fin j → Fin n}
    (side : (∀ i, (f i).val < n/2) ∨ ∀ i, n/2 ≤ (f i).val) {p s r : Fin j}
    (ps : f p < f s) (sr : f s ≤ f r) :
    ∃ m, offset (f s) (f r) < m ∧ m+w ≤ offset (f s) (f p) ∧
      StrictMono (pick (k := w) (f s) m) ∧
      ((∀ u t, pick (k := w) (f s) m u < f t) ∨ ∀ u t, f t < pick (k := w) (f s) m u) := by
  have bs := (f s).isLt
  have ps := Fin.lt_def.mp ps
  have sr := Fin.le_def.mp sr
  have near : offset (f s) (f r) = (f r).val-(f s).val := by
    unfold offset clock; rw [ite_eq_left (Fin.le_def.mpr sr)]
  have far : offset (f s) (f p) = n+(f p).val-(f s).val := by
    unfold offset clock; rw [ite_eq_right (by rw [Fin.le_def]; omega)]
  rcases side with low | high
  · -- The window starts at the middle column.
    have val (u : Fin w) : (pick (f s) (n/2-(f s).val) u).val = n/2+u.val := by
      have := u.isLt
      have := low s
      change (n/2-(f s).val+u.val+(f s).val)%n = _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨n/2-(f s).val,?_,?_,fun u v uv => ?_,.inr fun u t => ?_⟩
    · have := low r; have := low s; omega
    · have := low s; omega
    · have := Fin.lt_def.mp uv
      rw [Fin.lt_def,val,val]; omega
    have := low t
    rw [Fin.lt_def,val]; omega
  -- The window consists of the first w columns.
  have val (u : Fin w) : (pick (f s) (n-(f s).val) u).val = u.val := by
    have := u.isLt
    change (n-(f s).val+u.val+(f s).val)%n = _
    rw [show n-(f s).val+u.val+(f s).val = u.val+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨n-(f s).val,?_,?_,fun u v uv => ?_,.inl fun u t => ?_⟩
  · have := (f r).isLt; omega
  · have := high p; omega
  · have := Fin.lt_def.mp uv
    rw [Fin.lt_def,val,val]; omega
  have := high t
  have := u.isLt
  rw [Fin.lt_def,val]; omega

/-- The second strip and all choices on it. The constants depend only on
the excluded biclique t, the size w × δ of the new ring and the number κ
of bars wanted between the two spare ones. -/
theorem Twin.tie (t w κ δ : ℕ) (hw : 4 ≤ w) (some : 0 < δ) :
    ∃ p r c₁ q₁ n₁ d₁ w₁ k : ℕ, 0 < p ∧ p < r ∧ 9 ≤ c₁ ∧
    ∀ {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m : ℕ}
      {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
      {A : Surface S (Set.range f) m} {i : Fin q} {n d c e N M ℓ : ℕ}
      {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
      {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
      {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
      (tw : Twin a A h g W K ℓ N M) (D₀ : Column.Rotation (tw.act 0).P)
      (D₁ : Column.Rotation (tw.act 1).P) (b : tw.Cut 0 D₀ r c₁ q₁) (b' : tw.Cut 1 D₁ r c₁ q₁)
      (x : Fin p → Fin (tw.cols 0)) (y : Fin p → Fin (tw.cols 1)),
      n₁ ≤ N → d₁ ≤ M → Base t G S Z A cell net i W K H →
      Injective x → Injective y → b.linked b' x y →
      ∃ (σ : b.Second b' k w₁) (o : Tie tw σ w δ), o.x+κ+3 ≤ o.y := by
  -- The number of bars, the width of the test strip, and the first gap.
  obtain ⟨k,hk⟩ : ∃ k, k = 2*δ+κ+6 := ⟨_,rfl⟩
  obtain ⟨v,hv⟩ : ∃ v, v = guardedWidth (t+t) (k+2)+1 := ⟨_,rfl⟩
  obtain ⟨p,hp⟩ : ∃ p, p = 2*((v-1)*(v-1)+1) := ⟨_,rfl⟩
  obtain ⟨c₁,hc⟩ : ∃ c₁, c₁ = 1+2*Mesh.jumpCost (t+t)+3+9 := ⟨_,rfl⟩
  refine ⟨p,p+1,c₁,6*(t+t)+3,2*w,p+1+c₁+δ+3,2*Mesh.jumpCost (t+t),k,
    by omega,by omega,by omega,?_⟩
  intro V _ G H S Z W K q m f cell net A i n d c e N M ℓ a D h g tw D₀ D₁ b b' x y hN hM
    base _ _ link
  -- The strip, with two more bars than needed, and then its inner part.
  obtain ⟨σ₀⟩ := b.second_of_linked b' tw.dis (t := k+2) link le_rfl (by omega : 0 < v)
    hp.ge (by omega) (by omega) (by omega) (b.no_clique b' (tw.common_no base))
  obtain ⟨σ,framed,-⟩ := σ₀.inner
  have last := σ.last
  have pos : 0 < k := by omega
  -- The two dividing bars.
  have s : Selection σ.w σ.l (σ.l+δ+2) (σ.l+k+1-δ-2) (σ.l+k+1) δ :=
    Selection.choose (by omega) (by omega)
  obtain ⟨E⟩ := σ.ladder.divide (i := σ.l+δ+2) (j := σ.l+k+1-δ-2) (by omega) (by omega)
    (by omega)
  -- Both rings have further rows after those of the new ring.
  have room₀ : p+1+c₁+δ+2 < tw.deep 0 := by have := tw.depth 0; omega
  have room₁ : p+1+c₁+δ+2 < tw.deep 1 := by have := tw.depth 1; omega
  obtain ⟨h₀,o₀⟩ := b.nest.orient (p+1+c₁+δ+1) (by omega) (by omega)
  obtain ⟨h₁,o₁⟩ := b'.nest.orient (p+1+c₁+δ+1) (by omega) (by omega)
  -- The free columns lie in the half of the first ring without the strip.
  obtain ⟨l,lo,hi,inc,side⟩ := free_window (w := w) (hN.trans (tw.many 0)) σ.side
    (p := s.slot σ.l) (s := s.slot (σ.l+k+1-δ-2-1)) (r := s.slot (σ.l+k+1))
    (σ.inc (Fin.lt_def.mpr (by rw [s.value (by omega),s.value (by omega)]; omega)))
    (σ.inc.monotone (Fin.le_def.mpr (by rw [s.value (by omega),s.value le_rfl]; omega)))
  -- The long sector of the first ring.
  have up : StrictMono (clock (⟨0,(σ.f (s.slot σ.l)).pos⟩ : Fin (tw.cols 0)) ∘ σ.f) :=
    fun x y e => by
      simpa only [comp_apply,clock_zero (o := (⟨0,(σ.f (s.slot σ.l)).pos⟩ : Fin _)) rfl]
        using Fin.lt_def.mp (σ.inc e)
  obtain ⟨L⟩ := o₀.lune (q := δ) b.nest b.mid (tw.act 0).robust (by omega) (by omega)
    (by omega)
    (s.single_inc (tw.act 0).U (by omega) (by omega) up)
  obtain ⟨f₀,f₁,A₀,A₁,eq₀,eq₁,short,ring,robust,U,cross,start,stop,mid,rows⟩ :=
    loop tw.dis s pos some hw L lo hi o₁ (by omega) (by omega) E (tw.act 1).robust
  -- The complementary arcs are those of the strip.
  obtain ⟨M₀,-,same₀⟩ := σ.order
  obtain ⟨M₁,-,same₁⟩ := σ.order'
  obtain rfl := eq₀ M₀ same₀
  obtain rfl := eq₁ M₁ same₁
  exact ⟨σ,{
    framed := framed, pos := pos, some := some
    x := σ.l+δ+2, y := σ.l+k+1-δ-2, cut := E, sel := s
    more₀ := room₀, more₁ := room₁, h₀ := h₀, h₁ := h₁, o₀ := o₀, o₁ := o₁
    f₀ := f₀, f₁ := f₁, M₀ := A₀, M₁ := A₁, same₀ := same₀, same₁ := same₁
    short := short, ring := ring, robust := robust, U := U, crossing := cross
    col := Channel.Fan.pick (s.late σ.f).spare l, inc := inc, side := side
    start := start, stop := stop, mid := mid
    later := fun v hv t vt tr => (rows v hv).1 t vt (by omega)
    block := fun v hv => (rows v hv).2 },by dsimp only; omega⟩

#print axioms Twin.common_no
#print axioms free_window
#print axioms Twin.tie
end GNRS.Tiles
