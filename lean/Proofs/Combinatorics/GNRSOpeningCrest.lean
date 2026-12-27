import Proofs.Combinatorics.GNRSOpeningAside
import Proofs.Combinatorics.GNRSCappingFrame

/-!
# The four sectors around a planar strip

The two sides of a planar strip are met in opposite directions, so the
rim reads: the first side, the inner gap, the second side backwards, the
outer gap. Four radial paths next to the bars m and z cut the annulus
between rows c and b. Two opposite sectors extend the middle of the
strip to row b. The other two lie over the two gaps and will form two
different rings.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

/-- Names for all parts of the rims of rows c and b. -/
structure Crest (x : Extract a h W K true k room)
    (g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim)
    (s : Fan.Selection x.w x.l m z (x.l+k+1) δ) (F : x.Cut m z) where
  A : List V
  C : List V
  B₀ : List V
  B₁ : List V
  D₀ : List V
  D₁ : List V
  X₁ : List V
  X₂ : List V
  X₃ : List V
  X₄ : List V
  P₁ : List V
  P₂ : List V
  P₃ : List V
  P₄ : List V
  upper : F.U₁ = D₁ ++ a.U.start c (x.row.x (s.slot (m+1))) ::
    (A ++ a.U.start c (x.row.x (s.slot (z-1))) :: B₀)
  lower : F.O₁ = B₁ ++ a.U.start c (x.row.y (s.slot (z-1))) ::
    (C ++ a.U.start c (x.row.y (s.slot (m+1))) :: D₀)
  sectors : (h.sheet a.robust).Sectors (g.sheet a.robust)
    (a.U.start c (x.row.x (s.slot (m+1)))) (a.U.start c (x.row.x (s.slot (z-1))))
    (a.U.start c (x.row.y (s.slot (z-1)))) (a.U.start c (x.row.y (s.slot (m+1))))
    (a.U.stop (b-1) (x.row.x (s.slot (m+1)))) (a.U.stop (b-1) (x.row.x (s.slot (z-1))))
    (a.U.stop (b-1) (x.row.y (s.slot (z-1)))) (a.U.stop (b-1) (x.row.y (s.slot (m+1))))
    A (B₀ ++ x.pin true z :: (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.c ::
        (F.O₂ ++ x.pin false z :: B₁)))) C
      (D₀ ++ x.pin false m :: (F.O₀ ++ x.rung.box.r :: (x.A' ++ x.rung.box.a ::
        (F.U₀ ++ x.pin true m :: D₁)))) X₁ X₂ X₃ X₄ P₁ P₂ P₃ P₄
  p₁ : nodes (Depth.segment (a.U.start c (x.row.x (s.slot (m+1)))) P₁
    (a.U.stop (b-1) (x.row.x (s.slot (m+1))))) ⊆
      a.U.privatePath c b (x.row.x (s.slot (m+1)))
  p₂ : nodes (Depth.segment (a.U.start c (x.row.x (s.slot (z-1)))) P₂
    (a.U.stop (b-1) (x.row.x (s.slot (z-1))))) ⊆
      a.U.privatePath c b (x.row.x (s.slot (z-1)))
  p₃ : nodes (Depth.segment (a.U.start c (x.row.y (s.slot (z-1)))) P₃
    (a.U.stop (b-1) (x.row.y (s.slot (z-1))))) ⊆
      a.U.privatePath c b (x.row.y (s.slot (z-1)))
  p₄ : nodes (Depth.segment (a.U.start c (x.row.y (s.slot (m+1)))) P₄
    (a.U.stop (b-1) (x.row.y (s.slot (m+1))))) ⊆
      a.U.privatePath c b (x.row.y (s.slot (m+1)))

namespace Extract
variable (x : Extract a h W K true k room)

theorem down : x.row.Down := x.sorted

/-- All parts of the rim at once. -/
theorem open_rim (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k)
    (s : Fan.Selection x.w x.l m z (x.l+k+1) δ) (F : x.Cut m z) {A B C B' : List V}
    (outer : (a.U.wheel c).rim ~r Depth.Strip.four
      (a.U.start c (x.row.x (s.slot (m+1)))) A (a.U.start c (x.row.x (s.slot (z-1)))) B
      (a.U.start c (x.row.y (s.slot (z-1)))) C (a.U.start c (x.row.y (s.slot (m+1)))) B') :
    ∃ B₀ B₁ D₀ D₁,
      F.U₁ = D₁ ++ a.U.start c (x.row.x (s.slot (m+1))) ::
        (A ++ a.U.start c (x.row.x (s.slot (z-1))) :: B₀) ∧
      F.O₁ = B₁ ++ a.U.start c (x.row.y (s.slot (z-1))) ::
        (C ++ a.U.start c (x.row.y (s.slot (m+1))) :: D₀) ∧
      B = B₀ ++ x.pin true z :: (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.c ::
        (F.O₂ ++ x.pin false z :: B₁))) ∧
      B' = D₀ ++ x.pin false m :: (F.O₀ ++ x.rung.box.r :: (x.A' ++ x.rung.box.a ::
        (F.U₀ ++ x.pin true m :: D₁))) := by
  have rim := (a.U.wheel c).rotation x.o
  have lm := s.lm
  have mz := s.middle
  have zr := s.zr
  have ltx {i j} (ij : i < j) (jr : j ≤ x.l+k+1) :
      offset x.o (x.row.x (s.slot i)) < offset x.o (x.row.x (s.slot j)) :=
    offset_mono _ (x.row.first (s.before ij jr))
  have lty {i j} (ij : i < j) (jr : j ≤ x.l+k+1) :
      offset x.o (x.row.y (s.slot j)) < offset x.o (x.row.y (s.slot i)) :=
    offset_mono _ (x.down (s.before ij jr))
  have top := marks (a.U.wheel c) x.o
    [(x.row.x (s.slot m),x.pin true m),(x.row.x (s.slot (m+1)),a.U.start c _),
      (x.row.x (s.slot (z-1)),a.U.start c _),(x.row.x (s.slot z),x.pin true z)]
    (by
      have p := ltx (i := m) (j := m+1) (by omega) (by omega)
      have q := ltx (i := m+1) (j := z-1) (by omega) (by omega)
      have r := ltx (i := z-1) (j := z) (by omega) (by omega)
      simp only [List.pairwise_cons,mem_cons,not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨⟨p,p.trans q,(p.trans q).trans r⟩,⟨q,q.trans r⟩,r,?_⟩
      simp)
    (by
      simp only [mem_cons,not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨?_,a.U.first c cd _,a.U.first c cd _,?_⟩
      · rw [s.pin_at x.upper (by omega)]; exact gate_block hc cd _
      rw [s.pin_at x.upper (by omega)]; exact gate_block hc cd _)
  have bot := marks (a.U.wheel c) x.o
    [(x.row.y (s.slot z),x.pin false z),(x.row.y (s.slot (z-1)),a.U.start c _),
      (x.row.y (s.slot (m+1)),a.U.start c _),(x.row.y (s.slot m),x.pin false m)]
    (by
      have p := lty (i := m) (j := m+1) (by omega) (by omega)
      have q := lty (i := m+1) (j := z-1) (by omega) (by omega)
      have r := lty (i := z-1) (j := z) (by omega) (by omega)
      simp only [List.pairwise_cons,mem_cons,not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨⟨r,r.trans q,(r.trans q).trans p⟩,⟨q,q.trans p⟩,p,?_⟩
      simp)
    (by
      simp only [mem_cons,not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨?_,a.U.first c cd _,a.U.first c cd _,?_⟩
      · rw [s.pin_at x.lower (by omega)]; exact gate_block hc cd _
      rw [s.pin_at x.lower (by omega)]; exact gate_block hc cd _)
  exact quarters (a.U.wheel c).neat rim (x.forward hc cd hk) F.upper F.lower
    (by simpa using top) (by simpa using bot) outer

theorem crest (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 2 ≤ c)
    (cb : c < b) (bd : b < d) (hk : 2 ≤ k) (s : Fan.Selection x.w x.l m z (x.l+k+1) δ)
    (F : x.Cut m z) : Nonempty (Crest x g s F) := by
  have lm := s.lm
  have mz := s.middle
  have zr := s.zr
  have ij : offset x.o (x.row.x (s.slot (m+1))) < offset x.o (x.row.x (s.slot (z-1))) :=
    offset_mono _ (x.row.first (s.before (by omega) (by omega)))
  have jk : offset x.o (x.row.x (s.slot (z-1))) < offset x.o (x.row.y (s.slot (z-1))) :=
    offset_mono _ (x.row.apart _ _)
  have kt : offset x.o (x.row.y (s.slot (z-1))) < offset x.o (x.row.y (s.slot (m+1))) :=
    offset_mono _ (x.down (s.before (by omega) (by omega)))
  obtain ⟨A,B,C,B',X₁,X₂,X₃,X₄,P₁,P₂,P₃,P₄,w,p₁,p₂,p₃,p₄⟩ :=
    v.quadrants u.nest o a.robust hc cb bd ij jk kt
  obtain ⟨B₀,B₁,D₀,D₁,e₁,e₂,rfl,rfl⟩ := x.open_rim (by omega) (by omega) hk s F w.outer
  exact ⟨⟨A,C,B₀,B₁,D₀,D₁,X₁,X₂,X₃,X₄,P₁,P₂,P₃,P₄,e₁,e₂,w,p₁,p₂,p₃,p₄⟩⟩

end Extract

#print axioms Extract.open_rim
#print axioms Extract.crest
end GNRS.Tiles
