module

public import Proofs.Combinatorics.GNRSOpeningOff
public import Proofs.Combinatorics.GNRSOpeningRecut
public import Proofs.Combinatorics.GNRSOpeningRest
public import Proofs.Combinatorics.GNRSOpeningReach
public import Proofs.Combinatorics.GNRSOpeningBypass
public import Proofs.Combinatorics.GNRSGluingRoutes
public import Proofs.Combinatorics.GNRSGluingNarrow
public import Proofs.Combinatorics.GNRSSurgeryShapeStages

/-!
# Two rings after a planar strip

This is the stage `Opening`. Divide the strip by two bars m and z with
the arms between them. The middle piece and two short sectors of the
annulus go to the surface, which then has two openings. Each outer piece
of the strip and the sector over its gap form a protected ring.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m₀ t : ℕ} {i : Fin q}
  {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m₀} {n d c e k δ : ℕ}
  {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
  {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}

theorem Extract.twin {ℓ n₁ d₁ : ℕ} (x : Extract a h W K true (2*δ+ℓ+6) (n₁+4)) (fr : x.Framed)
    (base : Base t G S Z A cell net i W K H) (ok : Narrow G (net i) (cell i) Z)
    (u : a.Cuts D) (o : Oriented a.U c h) (w : Oriented a.U e g) (hc : 2 ≤ c)
    (ce : c+δ+1 < e) (ed : e ≤ d) (pos : 0 < δ) (deep : d₁ ≤ δ) :
    Nonempty (Twin a A h g W K ℓ n₁ d₁) := by
  -- The two dividing bars, with ℓ bars between the spare columns.
  obtain ⟨m,hm⟩ : ∃ m, m = x.l+δ+2 := ⟨_,rfl⟩
  obtain ⟨z,hz⟩ : ∃ z, z = m+3+ℓ := ⟨_,rfl⟩
  have last := x.last
  have s : Fan.Selection x.w x.l m z (x.l+(2*δ+ℓ+6)+1) δ :=
    ⟨by omega,by omega,by omega,by omega⟩
  obtain ⟨F⟩ : Nonempty (x.Cut m z) := x.rung.ladder.divide (by omega) (by omega) (by omega)
  -- The strip is glued at row b, just after the rows of the rings.
  obtain ⟨b,hb⟩ : ∃ b, b = c+δ+1 := ⟨_,rfl⟩
  have cb : c+δ < b := by omega
  have be : b < e := by omega
  obtain ⟨gb,v⟩ := u.nest.orient b (by omega) (by omega)
  obtain ⟨gq,oq⟩ := u.nest.orient (c+δ) (by omega) (by omega)
  obtain ⟨y⟩ := x.crest u o v hc (by omega) (by omega) (by omega) s F
  -- Windows of unused columns in both gaps.
  obtain ⟨sp₁,sp₀⟩ := s.decreasing_space x.down x.wide
  obtain ⟨l₁,e₁⟩ : ∃ l₁, l₁ = offset x.o (x.row.x (s.slot (x.l+(2*δ+ℓ+6)+1)))+1 := ⟨_,rfl⟩
  obtain ⟨l₀,e₀⟩ : ∃ l₀, l₀ =
    offset (x.row.y (s.slot (m+1))) (x.row.y (s.slot x.l))+1 := ⟨_,rfl⟩
  have lo₁ : offset x.o (x.row.x (s.slot (x.l+(2*δ+ℓ+6)+1))) < l₁ := by omega
  have hi₁ : l₁+(n₁+4) ≤ offset x.o (x.row.y (s.slot (x.l+(2*δ+ℓ+6)+1))) := e₁ ▸ sp₁
  have lo₀ : offset (x.row.y (s.slot (m+1))) (x.row.y (s.slot x.l)) < l₀ := by omega
  have hi₀ : l₀+(n₁+4) ≤ offset (x.row.y (s.slot (m+1))) (x.row.x (s.slot x.l)) := e₀ ▸ sp₀
  obtain ⟨ro,bo,C₀,cr₀,st₀,sp₀',mi₀,bl₀,off₀⟩ :=
    y.outRing u o v hc cb (by omega) pos (by omega) oq lo₀ hi₀
  obtain ⟨ri,bi,C₁,cr₁,st₁,sp₁',mi₁,bl₁,off₁⟩ :=
    y.inRing u o v hc cb (by omega) pos (by omega) oq lo₁ hi₁
  let A₀ := y.outActive ro ri bo cr₀ (y.out_clean fr)
  let A₁ := y.inActive ro ri bi cr₁ (y.in_clean fr)
  obtain ⟨v₀,band,bx,by',down,mono₀,mono₁,lead,mid,back⟩ :=
    x.recut s (by omega : 0 < n₁+4) lo₁ hi₁ lo₀ hi₀
  have pl₀ := y.child fr u o v w hc cb be ed pos (by omega) ro ri A₀ ⟨v₀,mono₀⟩
    st₀ sp₀' mi₀ bl₀ oq off₀ (y.out_conn u o v hc cb be ed lo₀ hi₀)
  have pl₁ := y.child fr u o v w hc cb be ed pos (by omega) ro ri A₁ ⟨v₀,mono₁⟩
    st₁ sp₁' mi₁ bl₁ oq off₁ (y.in_conn u o v hc cb be ed lo₁ hi₁)
  obtain ⟨C,sep,clean,step,window⟩ :=
    y.glued fr base u o v ok (by omega) (by omega) (by omega) ro ri
  have core : gb.core ⊆ K := (core_mono u o v (by omega) (by omega) (by omega)).trans x.core
  have old := base.old u x.trim ok (by omega) (by omega) core
  obtain ⟨R,same₀,same₁,re₀,re₁,priv,ord⟩ :=
    y.reach (S := S) u o v hc (by omega) (by omega) old band bx by'
  -- The arms.
  let Q (j : Fin ℓ) : ℕ := m+2+j
  have qw (j) : Q j < x.w := by have := j.isLt; simp only [Q]; omega
  have inj : Injective Q := fun i j eq => Fin.ext (by simp only [Q] at eq; omega)
  have ql (j) : x.l < Q j := by simp only [Q]; omega
  have qr (j) : Q j < x.l+(2*δ+ℓ+6)+1 := by have := j.isLt; simp only [Q]; omega
  let pk (j : Fin ℓ) : Fin (2*δ+ℓ+6) := ⟨δ+3+j,by have := j.isLt; omega⟩
  have px (j) : band.x (pk j) = x.row.x ⟨Q j,qw j⟩ := by
    rw [bx]; congr 1; exact Fin.ext (by simp only [Q,pk]; omega)
  have py (j) : band.y (pk j) = x.row.y ⟨Q j,qw j⟩ := by
    rw [by']; congr 1; exact Fin.ext (by simp only [Q,pk]; omega)
  have fam : (Finset.univ.image fun j => ({band.x (pk j),band.y (pk j)} : Chord n)) =
      x.barFamily Q qw := by
    unfold Extract.barFamily Extract.barChord
    simp only [px,py]
  have free (j) := y.bar_free u o v hc cb be ed ro ri (t := Q j)
    (by simp only [Q]; omega) (by have := j.isLt; simp only [Q]; omega) (qw j)
  have aside {f' : Fin (n₁+4) → Fin n}
      (ne : ∀ i j, f' i ≠ band.x (pk j) ∧ f' i ≠ band.y (pk j)) :
      Aside a x.trim.press y.cell f' c e (x.barFamily Q qw) (x.barArm Q qw e) := by
    refine x.barArm_aside qw inj ql qr u o (by omega) (by omega) ed le_rfl
      (y.cell_sub ro ri) (fun j => (free j).1) (fun j p hp => ?_) fun i j hp => ?_
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact (free j).2.1
      rw [Finset.mem_singleton.mp hp]
      exact (free j).2.2
    rcases Finset.mem_insert.mp hp with hp | hp
    · exact (ne i j).1 (hp.trans (px j).symm)
    exact (ne i j).2 ((Finset.mem_singleton.mp hp).trans (py j).symm)
  have less {p r : Fin n} (lt : clock v₀ p < clock v₀ r) : p ≠ r :=
    fun eq => lt.ne (congrArg _ eq)
  exact ⟨{
    trim := x.trim
    S' := S ∪ gb.core ∪ y.midSet
    r := ![y.bareOut,y.bareIn]
    surf := C
    clean := clean
    T₂ := y.cell
    E₂ := y.graph
    step := step
    window := window
    sep := sep
    cols := fun _ => n₁+4
    deep := fun _ => δ
    act := fun | 0 => A₀ | 1 => A₁
    many := fun _ => by omega
    depth := fun _ => deep
    dis := y.rings_apart
    col := fun | 0 => pick (x.row.y (s.slot (m+1))) l₀ | 1 => pick x.o l₁
    base := fun _ => c
    place := fun | 0 => pl₀.1 | 1 => pl₁.1
    blocks := fun
      | 0 => fun i hi x => (bl₀ i (by omega) x).subset
      | 1 => fun i hi x => (bl₁ i (by omega) x).subset
    N := x.N
    B := x.B
    crooked := x.crooked
    routes := x.routes
    v := v₀
    k := 2*δ+ℓ+6
    pos := by omega
    band := band
    down := down
    mono := fun | 0 => mono₀ | 1 => mono₁
    lead := lead
    mid := mid
    back := back
    rest := y.rest u o v ok hc (by omega) (by omega) old band bx by'
    reach := ⟨b,by omega,by omega,R,fun | 0 => same₀ | 1 => same₁,fun p _ => re₀ p,
      fun p _ => re₁ p,fun p _ => priv p,fun j p r _ _ => ord j p r⟩
    pick := pk
    inc := fun i j lt => Fin.mk_lt_mk.mpr (by omega)
    arm := x.barArm Q qw e
    arms := by
      rw [fam]
      exact x.barArm_routes qw inj ql qr u o (by omega) (by omega) ed w
    free := by
      rw [fam]
      exact fun p hp => x.barArm_free qw inj ql qr u o (by omega) (by omega) ed hp
    aside := by
      rw [fam]
      exact fun
        | 0 => aside fun i j => ⟨less (lead i _),less ((lead i (pk j)).trans (band.apart (pk j) _))⟩
        | 1 => aside fun i j => ⟨(less (mid i _)).symm,less (back i _)⟩
    bypass := y.bypass ok ro ri }⟩

/-- S2 and S4 for a planar strip. -/
theorem opening (t s : ℕ) : Opening.{u} t s := by
  intro ℓ n₁ d₁
  refine ⟨2*(d₁+1)+ℓ+6+2,n₁+4,2,d₁+3,?_⟩
  intro V _ G H S Z W K q m f cell net A i n d c e a D h g st x
  obtain ⟨x',fr,-⟩ := x.inner
  have hi := st.high
  have sp := st.spare
  exact x'.twin fr st.base (st.site.faith i) st.cuts st.first st.second st.low
    (by omega) (by omega) (by omega) (by omega)
end GNRS.Tiles
