import Proofs.Combinatorics.GNRSFlatLayout
import Proofs.Combinatorics.GNRSFlatSwitch
import Proofs.Combinatorics.GNRSFlatTarget

/-!
# Testing four corners of a clean window

For the cross test choose the actual vertices through which vertical
grid edges enter the window. A cross can then be connected to the
rail bands directly, without using the rest of either corner cell.
-/

namespace GNRS.Flat.Layout
open SimpleGraph Disc

variable {V : Type*} {G : SimpleGraph V} {w h p s N : ℕ}
  (L : Layout w h p s N) (M : Mesh G w h) (Z : Set V) (i : Fin N)

/-- The candidate patch includes unmarked attachments to level seven. -/
def patch := hull G M.marks Z ((L.layers M).zone 7 i)

/-- The upper and lower rails start immediately outside level seven. -/
def frame (positive : 0 < w) : Mesh.Frame w h p := by
  have := L.rows (show 7 ≤ 8 by decide)
  exact ⟨0,w-1,L.top 7-1,L.bot 7+1,by omega,by omega,by omega,by omega⟩

/-- The four positions are numbered clockwise from top left. -/
def cx (j : Fin 4) := if j.val = 0 ∨ j.val = 3 then L.left 7 i else L.right 7 i
def cy (j : Fin 4) := if j.val < 2 then L.top 7 else L.bot 7

/-- Prescribed rim vertices of the four-terminal test and their
specified edges to the exterior. -/
structure Corners (f : Fin 4 → V) : Prop where
  cell : ∀ j, f j ∈ M.cell (L.cx i j) (L.cy j)
  nw : ∃ x ∈ M.cell (L.left 7 i) (L.top 7-1), G.Adj x (f 0)
  ne : ∃ x ∈ M.cell (L.right 7 i) (L.top 7-1), G.Adj x (f 1)
  se : ∃ x ∈ M.cell (L.right 7 i) (L.bot 7+1), G.Adj (f 2) x
  sw : ∃ x ∈ M.cell (L.left 7 i) (L.bot 7+1), G.Adj (f 3) x

theorem choose_corners : ∃ f, L.Corners M i f := by
  have := L.rows (show 7 ≤ 8 by decide)
  have := L.cols (show 7 ≤ 8 by decide) i
  have up (x) (xw : x < w) : Touch G (M.cell x (L.top 7-1)) (M.cell x (L.top 7)) := by
    have e := M.ver (y := L.top 7-1) xw (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ L.top 7 by omega)] at e
    exact e
  obtain ⟨a,ha,u,hu,e⟩ := up (L.left 7 i) (by omega)
  obtain ⟨b,hb,v,hv,g⟩ := up (L.right 7 i) (by omega)
  obtain ⟨t,ht,c,hc,j⟩ := M.ver (x := L.right 7 i) (y := L.bot 7) (by omega) (by omega)
  obtain ⟨z,hz,d,hd,k⟩ := M.ver (x := L.left 7 i) (y := L.bot 7) (by omega) (by omega)
  let f (m : Fin 4) :=
    if m.val = 0 then u else if m.val = 1 then v else if m.val = 2 then t else z
  refine ⟨f,?_,⟨a,ha,e⟩,⟨b,hb,g⟩,⟨c,hc,j⟩,⟨d,hd,k⟩⟩
  intro m
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact hu
  · exact hv
  · exact ht
  exact hz

theorem size :
    L.left 7 i < L.right 7 i ∧ L.right 7 i < w ∧
      L.top 7 < L.bot 7 ∧ L.bot 7 < h := by
  have h6 : 6 < 8 := by decide
  have h7 : 7 ≤ 8 := by decide
  have := L.west h6 i
  have := L.east h6 i
  have := L.north h6
  have := L.south h6
  have := L.cols h6.le i
  have := L.rows h6.le
  have := L.cols h7 i
  have := L.rows h7
  simp only [show 6+1 = 7 by decide] at *
  omega

theorem corner (j : Fin 4) :
    L.left 7 i ≤ L.cx i j ∧ L.cx i j ≤ L.right 7 i ∧
    L.top 7 ≤ L.cy j ∧ L.cy j ≤ L.bot 7 := by
  have := L.size i
  unfold cx cy
  split_ifs <;> omega

variable {L M Z i} {f : Fin 4 → V}

theorem Corners.inj (C : L.Corners M i f) : Function.Injective f := by
  intro j k eq
  have := L.size i
  have := L.corner i j
  have := L.corner i k
  have mem := C.cell j
  rw [eq] at mem
  have same := M.unique (by omega) (by omega) (by omega) (by omega) mem (C.cell k)
  unfold cx cy at same
  split_ifs at same <;> omega

theorem Corners.inside (C : L.Corners M i f) (j) :
    f j ∈ (L.layers M).zone 7 i := by
  obtain ⟨a,b,c,d⟩ := L.corner i j
  exact M.sub_rect a b c d (C.cell j)

theorem Corners.in_patch (C : L.Corners M i f) (clean : (L.layers M).Clean G Z i) (j) :
    f j ∈ L.patch M Z i :=
  mem_hull G _ (C.inside j) (Set.disjoint_left.mp clean.clear
    ((L.layers M).mono (by decide) le_rfl i (C.inside j)))

/-- A cross of the four prescribed vertices yields one switch with
both pairs of column positions fixed in advance. -/
theorem Corners.switch (C : L.Corners M i f) (positive : 0 < w)
    (bad : ¬ NoCross G (L.patch M Z i) f) :
    ∃ S : Mesh.Switch M (L.frame positive),
      S.a = L.left 7 i ∧ S.b = L.right 7 i ∧ S.c = L.left 7 i ∧ S.d = L.right 7 i ∧
      S.region ⊆ L.patch M Z i := by
  by_contra no
  apply bad
  intro j k l m jk kl lm P Q sp sq cp cq dis pj pl qk qm
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 1 := by omega
  obtain rfl : l = 2 := by omega
  obtain rfl : m = 3 := by omega
  have := L.size i
  have := L.rows (show 7 ≤ 8 by decide)
  have sub := Set.union_subset sp sq
  have free {t b} (bh : b < h) (cold : b < L.top 7 ∨ L.bot 7 < t) :
      Disjoint (P ∪ Q) (M.rect 0 (w-1) t b) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨x,y,_,xw,ty,yb,hz'⟩
    have small : x < w := by omega
    have high : y < h := by omega
    have in_zone := hull_marked (sub hz) (M.marked small high hz')
    have := L.locate M (show 7 ≤ 8 by decide) in_zone small high hz'
    omega
  obtain ⟨a,ha,e⟩ := C.nw
  obtain ⟨b,hb,g⟩ := C.ne
  obtain ⟨c,hc,hc'⟩ := C.se
  obtain ⟨d,hd,hd'⟩ := C.sw
  have span : 0 ≤ L.left 7 i ∧ L.left 7 i < L.right 7 i ∧ L.right 7 i ≤ w-1 := by omega
  exact no ⟨⟨_,_,_,_,span,span,P,Q,cp,cq,dis,⟨a,ha,_,pj,e⟩,⟨b,hb,_,qk,g⟩,
    ⟨_,qm,d,hd,hd'⟩,⟨_,pl,c,hc,hc'⟩,free (by dsimp [frame]; omega) (by dsimp [frame]; omega),
    free (by dsimp [frame]; omega) (by dsimp [frame]; omega)⟩,rfl,rfl,rfl,rfl,sub⟩

#print axioms choose_corners
#print axioms Corners.inj
#print axioms Corners.in_patch
#print axioms Corners.switch

end GNRS.Flat.Layout
