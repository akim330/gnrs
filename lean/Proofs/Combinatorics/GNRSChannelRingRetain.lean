module

public import Proofs.Combinatorics.GNRSChannelRingAssemble
public import Proofs.Combinatorics.GNRSChannelRingOriginal

/-!
# Obtaining a protected row directly from two cut columns

The input is a split into two sheets, with the old band inside
the annulus. The result is a real tile and disjoint paths in the
tile graph itself. Its selected radial lists are those of the old
channel in the original graph.
-/

@[expose] public section

namespace GNRS.Flat.Channel.Fan.Layout
open SimpleGraph Set Disc List Tiles Round Depth.Strip

variable {V : Type*} {G : SimpleGraph V} {n D a b d l width : ℕ}
  {U : Channel G n D} {o i g h k t j : Fin n} {x y : ℕ → Fin n}
  {A B O I P Q : List V} {S : Set V}
  [Fintype V] {D₀ : Column.Rotation G}
  {C : Sheet D₀ S (U.wheel a).rim} {H : Sheet D₀ S (U.wheel b).rim}
  (f : Layout U o a d x y i g h k t j)
  (r : C.Cuts H (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B O I P Q)
  (s : U.SpanAt a A g h k t)
  (cut : C.Split H r.sheet r.flip.sheet)
  (fit : U.band a (b-a) ⊆ C.zone H)
  (ab : a+d < b) (bd : b ≤ D)
  (west : nodes (Depth.segment (U.start a i) P (U.stop (b-1) i)) ⊆ U.privatePath a b i)
  (east : nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j)) ⊆ U.privatePath a b j)
  (two : Biconnected G S)

include f cut fit ab bd west east two

/-- An intermediate sector needed for its horizontal paths. -/
theorem rails :
    ∃ F, Disc.Patch r.sheet.graph r.sheet.face (U.markedRim a b i j O P Q s) F ∧
    ∃ M : Rails (tile r.sheet.graph r.sheet.face (U.markedRim a b i j O P Q s)) r.sheet.face
      (nodes (Depth.segment (U.stop (a-1) g) s.left (U.stop (a-1) h)))
      (nodes (Depth.segment (U.stop (a-1) k) s.right (U.stop (a-1) t))) d
      (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y),
      (∀ v ≤ d, U.Arch o a v (x v) (y v) (M.path v)) ∧
      ∀ v, 0 < v → v ≤ d → Disjoint (nodes (M.path v))
        (Tiles.shores (U.stop (a-1) h) s.lower (U.stop (a-1) k)
          (U.stop (a-1) t) (U.sectorTop a b i j O P Q s) (U.stop (a-1) g)) := by
  obtain ⟨F,m⟩ := marked_patch r s two
  have e := (f.assemble r s cut fit ab bd west east).rails m
  rw [U.thin_pin] at e
  obtain ⟨M,h,safe⟩ := e
  exact ⟨F,m,M,fun v hv => (h v hv).original f.fan.pos (f.fan.depth hv),safe⟩

/-- The first sector additionally carries the chosen interval
of old columns. Any interval strictly between the two inner
corner columns can be used. -/
theorem start (pos : 0 < d) (hw : 4 ≤ width)
    (lo : offset o h < l) (hi : l+width ≤ offset o k) :
    ∃ M : Tiled (tile r.sheet.graph r.sheet.face (U.markedRim a b i j O P Q s)) r.sheet.face
      (U.stop (a-1) h) s.lower (U.stop (a-1) k) s.right (U.stop (a-1) t)
      (U.sectorTop a b i j O P Q s) (U.stop (a-1) g) s.left d width
      (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y),
      M.Protected ∧ (∀ v ≤ d, U.Arch o a v (x v) (y v) (M.rails.path v)) ∧
      (∀ v ≤ d, ∀ u, M.window.block v u = (U.wheel (a+v)).block (pick o l u)) ∧
      M.window.start = (fun v u => U.start (a+v) (pick o l u)) ∧
      M.window.stop = (fun v u => U.stop (a+v) (pick o l u)) ∧
      M.window.mid = (fun v u => U.mid (a+v) (pick o l u)) := by
  obtain ⟨_,m⟩ := marked_patch r s two
  let u := spin o l
  have val : offset o u = l :=
    spin_inj o (offset_lt _ _) (by have := offset_lt o k; omega) (spin_offset _ _)
  have left : offset o h < offset o u := by omega
  have right : offset o u < offset o k := by omega
  have first := f.contact r.outer s left right
  have last := f.top_contact (P := P) (Q := Q) r.inner s (by omega) bd left right
  have run := f.assemble r s cut fit ab bd west east
  have e := run.start m hw (f.xh.trans lo) (hi.trans f.ky.le) pos
    (f.xh.trans left) (right.trans f.ky) (by rw [U.thin_pin]; exact first)
    (by rw [U.thin_pin]; exact last)
  rw [U.thin_pin] at e
  obtain ⟨M,safe,paths,blocks,start,stop,mid⟩ := e
  refine ⟨M,safe,fun v hv => (paths v hv).original f.fan.pos (f.fan.depth hv),?_,?_,?_,?_⟩
  · intro v hv j
    simp only [blocks,U.thin_block (f.fan.depth hv)]
  · rw [start]
    funext v i
    rw [U.thin_start]
  · rw [stop]
    funext v i
    rw [U.thin_pin]
  rw [mid]
  funext v i
  rw [U.thin_mid]

end GNRS.Flat.Channel.Fan.Layout
