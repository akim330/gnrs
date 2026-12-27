module

public import Proofs.Combinatorics.GNRSJoiningShort
public import Proofs.Combinatorics.GNRSJoiningMouth
public import Proofs.Combinatorics.GNRSChannelRingPins
public import Proofs.Combinatorics.GNRSChannelRingSupport

/-!
# The two annuli at the ends of the second strip

The columns of the strip cut each annulus along two spare columns between
the bars i and j. The resulting long sector has the mouth of the left part
of the strip on one side and the mouth of the right part on the other. In
the first annulus it carries the window for the new columns. In the second
annulus the statement is the same for both types of strip. Only its lists
are reversed in one of the two cases.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Strip Function List Column Channel Channel.Fan Tiles

variable {V : Type*} [Fintype V] {G P P' : SimpleGraph V}
  {Z K R J S : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
  {n d a c n' d' a' c' k q w₀ i j N r r' : ℕ} {U : Channel P n d} {T : Channel P' n' d'}

namespace ThreeCuts.Second

theorem offset_zero {o : Fin n} (h : o.val = 0) (x : Fin n) : offset o x = x.val := by
  rw [offset,clock_zero h,h,Nat.sub_zero]

variable {b : ThreeCuts G Z K R D₀ U a c q} {b' : ThreeCuts G Z J S D₁ T a' c' q}
  {σ : b.Second b' k w₀} (E : σ.Cut i j) (s : Selection σ.w σ.l i j (σ.l+k+1) N)

section Upper
variable {h : Halo G Z K R D₀ (U.wheel r).rim} {conn : Biconnected P K}

/-- The first annulus: rails, a window of consecutive columns, and the
short sector under the middle part of the strip. The rails stay off the
later parts of all columns. The third arc of the first wheel is A. -/
theorem upper_end (pos : 0 < k) (hN : 0 < N) {w m : ℕ} (hw : 4 ≤ w)
    (L : Lune b.active h conn (s.late σ.f).spare N (s.late σ.f) (s.early σ.f))
    (lo : offset (s.late σ.f).spare (s.late σ.f).inner < m)
    (hi : m+w ≤ offset (s.late σ.f).spare (s.early σ.f).inner) :
    ∃ (f : Fork (b.active.sheet conn) (h.sheet conn) (σ.pin true i) (σ.pin true j) E.U₁)
      (A : List V) (M : Tiled f.restG f.rest σ.box.b A σ.box.a E.U₀ (σ.pin true i) f.far
        (σ.pin true j) E.U₂ N w (U.stop (a+c-1) ∘ (s.late σ.f).rail)
        (U.stop (a+c-1) ∘ (s.early σ.f).rail)),
      (∀ t (ht : t < σ.w), i+1 < t → t+1 < j →
        _root_.Disjoint (U.fullColumn (a+c) r (σ.f ⟨t,ht⟩)) f.rest) ∧
      Arc (U.wheel (a+c)).rim σ.box.b A σ.box.a ∧ M.Protected ∧
      (∀ v ≤ N, ∀ t, v < t → a+c+t ≤ r → ∀ u,
        _root_.Disjoint (U.privatePath (a+c+t) r u) (nodes (M.rails.path v))) ∧
      (∀ v ≤ N, ∀ u, M.window.block v u =
        (U.wheel (a+c+v)).block (pick (s.late σ.f).spare m u)) ∧
      M.window.start = (fun v u => U.start (a+c+v) (pick (s.late σ.f).spare m u)) ∧
      M.window.stop = (fun v u => U.stop (a+c+v) (pick (s.late σ.f).spare m u)) ∧
      M.window.mid = (fun v u => U.mid (a+c+v) (pick (s.late σ.f).spare m u)) := by
  have nd := (U.wheel (a+c)).neat
  -- The columns strictly between the spare ones lie in the short sector.
  have short : ∀ t (ht : t < σ.w), i+1 < t → t+1 < j →
      _root_.Disjoint (U.fullColumn (a+c) r (σ.f ⟨t,ht⟩)) L.face := by
    intro t ht it tj
    have up := σ.inc
    have := E.jr
    let o₀ : Fin n := ⟨0,(σ.f ⟨t,ht⟩).pos⟩
    have one : (s.early σ.f).spare < σ.f ⟨t,ht⟩ :=
      up (Fin.lt_def.mpr (by rw [s.value (by omega)]; exact it))
    have two' : σ.f ⟨t,ht⟩ < (s.late σ.f).spare :=
      up (Fin.lt_def.mpr (by rw [s.value (by omega)]; dsimp only; omega))
    exact L.short_column (by have := b.pos; omega) (v := o₀)
      (by rw [offset_zero rfl,offset_zero rfl]; exact one)
      (by rw [offset_zero rfl,offset_zero rfl]; exact two')
  have pin {t} (h : t ≤ σ.l+k+1) : U.stop (a+c-1) (σ.f (s.slot t)) = σ.pin true t :=
    (s.pin_at σ.upper h).symm
  have ha : U.stop (a+c-1) (s.early σ.f).inner = σ.box.a := (pin (by omega)).trans σ.atA.symm
  have hb : U.stop (a+c-1) (s.late σ.f).inner = σ.box.b := (pin le_rfl).trans σ.atB.symm
  have hi' : U.stop (a+c-1) (s.early σ.f).outer = σ.pin true i :=
    pin (by have := E.ij; have := E.jr; omega)
  have hj' : U.stop (a+c-1) (s.late σ.f).outer = σ.pin true j := pin (by have := E.jr; omega)
  obtain ⟨u,v,w'⟩ := arcs_upper E pos
  -- Each marked arc of the sector is the corresponding arc of the strip.
  have right : L.span.right = E.U₀ :=
    Arc.unique nd (Arc.two (L.span.east L.cuts.outer)).1 (by rw [ha,hi']; exact u)
  have left : L.span.left = E.U₂ :=
    Arc.unique nd (Arc.two (L.span.west L.cuts.outer)).1 (by rw [hb,hj']; exact w')
  have mid : L.span.after ++ U.start (a+c) (s.early σ.f).spare ::
      (L.B ++ U.start (a+c) (s.late σ.f).spare :: L.span.before) = E.U₁ := by
    refine Arc.unique nd (p := U.stop (a+c-1) (s.early σ.f).outer)
      (q := U.stop (a+c-1) (s.late σ.f).outer) ?_ (by rw [hi',hj']; exact v)
    refine (Arc.two (Y := L.span.left ++ U.stop (a+c-1) (s.late σ.f).inner ::
      (L.span.lower ++ U.stop (a+c-1) (s.early σ.f).inner :: L.span.right)) ?_).1
    simpa [Depth.Strip.two] using L.span.tail L.cuts.outer
  have t := L.first hN hw lo hi
  rw [marked_tile] at t
  obtain ⟨M,p⟩ := t
  have base : ∃ (f : Fork (b.active.sheet conn) (h.sheet conn)
      (U.stop (a+c-1) (s.early σ.f).outer) (U.stop (a+c-1) (s.late σ.f).outer)
      (L.span.after ++ U.start (a+c) (s.early σ.f).spare ::
        (L.B ++ U.start (a+c) (s.late σ.f).spare :: L.span.before)))
      (A : List V) (M : Tiled f.restG f.rest (U.stop (a+c-1) (s.late σ.f).inner) A
        (U.stop (a+c-1) (s.early σ.f).inner) L.span.right (U.stop (a+c-1) (s.early σ.f).outer)
        f.far (U.stop (a+c-1) (s.late σ.f).outer) L.span.left N w
        (U.stop (a+c-1) ∘ (s.late σ.f).rail) (U.stop (a+c-1) ∘ (s.early σ.f).rail)),
      (∀ t (ht : t < σ.w), i+1 < t → t+1 < j →
        _root_.Disjoint (U.fullColumn (a+c) r (σ.f ⟨t,ht⟩)) f.rest) ∧
      Arc (U.wheel (a+c)).rim (U.stop (a+c-1) (s.late σ.f).inner) A
        (U.stop (a+c-1) (s.early σ.f).inner) ∧ M.Protected ∧
      (∀ v ≤ N, ∀ t, v < t → a+c+t ≤ r → ∀ u,
        _root_.Disjoint (U.privatePath (a+c+t) r u) (nodes (M.rails.path v))) ∧
      (∀ v ≤ N, ∀ u, M.window.block v u =
        (U.wheel (a+c+v)).block (pick (s.late σ.f).spare m u)) ∧
      M.window.start = (fun v u => U.start (a+c+v) (pick (s.late σ.f).spare m u)) ∧
      M.window.stop = (fun v u => U.stop (a+c+v) (pick (s.late σ.f).spare m u)) ∧
      M.window.mid = (fun v u => U.mid (a+c+v) (pick (s.late σ.f).spare m u)) :=
    ⟨L.fork,_,M,short,(Arc.two (L.span.base L.cuts.outer)).1,p.1,fun v hv t vt tr _ =>
      L.banks.fan.below vt tr L.high.le (p.2.1 v hv) hv,p.2.2⟩
  rw [mid,right,left,ha,hb,hi',hj'] at base
  exact base
end Upper

section Lower
variable {h : Halo G Z J S D₁ (T.wheel r').rim} {conn : Biconnected P' J}

/-- The second annulus supplies rails from the left to the right part of
the strip, for either type. The third arc of the second wheel is A. -/
theorem lower_end (pos : 0 < k) (o : Oriented T r' h) (deep : a'+c'+N < r') (hr : r' < d') :
    ∃ (f : Fork (b'.active.sheet conn) (h.sheet conn) (σ.pin false j) (σ.pin false i) E.O₁)
      (F : SimpleGraph V) (A : List V)
      (_ : Traversal F f.rest σ.box.r A σ.box.c E.O₂ (σ.pin false j) f.far
        (σ.pin false i) E.O₀ N (T.stop (a'+c'-1) ∘ (s.early σ.g).rail)
        (T.stop (a'+c'-1) ∘ (s.late σ.g).rail)),
      tile F f.rest (Depth.Strip.four σ.box.r A σ.box.c E.O₂ (σ.pin false j) f.far
        (σ.pin false i) E.O₀) = f.restG ∧
      (∀ t (ht : t < σ.w), i+1 < t → t+1 < j →
        _root_.Disjoint (T.fullColumn (a'+c') r' (σ.g ⟨t,ht⟩)) f.rest) ∧
      ∀ M, Depth.Surface.Same (T.wheel (a'+c')).rim
        (Depth.Strip.two σ.box.c σ.box.O σ.box.r M) → A = M := by
  have nd := (T.wheel (a'+c')).neat
  have p1 := b'.pos
  have p2 := b'.space
  have pin {t} (h : t ≤ σ.l+k+1) : T.stop (a'+c'-1) (σ.g (s.slot t)) = σ.pin false t :=
    (s.pin_at σ.lower h).symm
  have ha : T.stop (a'+c'-1) (s.early σ.g).inner = σ.box.r := (pin (by omega)).trans σ.atR.symm
  have hb : T.stop (a'+c'-1) (s.late σ.g).inner = σ.box.c := (pin le_rfl).trans σ.atC.symm
  have hi' : T.stop (a'+c'-1) (s.early σ.g).outer = σ.pin false i :=
    pin (by have := E.ij; have := E.jr; omega)
  have hj' : T.stop (a'+c'-1) (s.late σ.g).outer = σ.pin false j :=
    pin (by have := E.jr; omega)
  let o₀ : Fin n' := ⟨0,((s.early σ.g).inner).pos⟩
  cases rev : σ.rev
  · -- The strip is reversed, so the sector is traversed backwards.
    have inc : StrictMono (Bend.clock o₀ ∘ σ.g) := fun x y e => by
      have m : StrictMono σ.g := by simpa [rev] using σ.sorted
      simpa only [comp_apply,clock_zero (o := o₀) rfl] using Fin.lt_def.mp (m e)
    obtain ⟨L⟩ := o.lune (q := N) b'.nest b'.mid conn (by omega) deep hr
      (s.single_inc T (by omega) (by omega) inc)
    have short : ∀ R, R = L.face → ∀ t (ht : t < σ.w), i+1 < t → t+1 < j →
        _root_.Disjoint (T.fullColumn (a'+c') r' (σ.g ⟨t,ht⟩)) R := by
      rintro _ rfl t ht it tj
      have := E.jr
      have up : StrictMono σ.g := by simpa [rev] using σ.sorted
      exact L.short_column (by omega) (v := o₀)
        (by rw [offset_zero rfl,offset_zero rfl]
            exact up (Fin.lt_def.mpr (by rw [s.value (by omega)]; exact it)))
        (by rw [offset_zero rfl,offset_zero rfl]
            exact up (Fin.lt_def.mpr (by rw [s.value (by omega)]; dsimp only; omega)))
    obtain ⟨u,v,w⟩ := arcs_lower' E pos rev
    have right : L.span.right = E.O₀.reverse :=
      Arc.unique nd (Arc.two (L.span.east L.cuts.outer)).1 (by rw [ha,hi']; exact w)
    have left : L.span.left = E.O₂.reverse :=
      Arc.unique nd (Arc.two (L.span.west L.cuts.outer)).1 (by rw [hb,hj']; exact u)
    have mid : L.span.after ++ T.start (a'+c') (s.early σ.g).spare ::
        (L.B ++ T.start (a'+c') (s.late σ.g).spare :: L.span.before) = E.O₁.reverse := by
      refine Arc.unique nd (p := T.stop (a'+c'-1) (s.early σ.g).outer)
        (q := T.stop (a'+c'-1) (s.late σ.g).outer) ?_ (by rw [hi',hj']; exact v)
      refine (Arc.two (Y := L.span.left ++ T.stop (a'+c'-1) (s.late σ.g).inner ::
        (L.span.lower ++ T.stop (a'+c'-1) (s.early σ.g).inner :: L.span.right)) ?_).1
      simpa [Depth.Strip.two] using L.span.tail L.cuts.outer
    obtain ⟨M,-⟩ := L.second
    obtain ⟨M',-,-⟩ := M.flip
    have base : ∃ (f : Fork (b'.active.sheet conn) (h.sheet conn)
        (T.stop (a'+c'-1) (s.early σ.g).outer) (T.stop (a'+c'-1) (s.late σ.g).outer)
        (L.span.after ++ T.start (a'+c') (s.early σ.g).spare ::
          (L.B ++ T.start (a'+c') (s.late σ.g).spare :: L.span.before)))
        (F : SimpleGraph V) (A : List V)
        (_ : Traversal F f.rest (T.stop (a'+c'-1) (s.early σ.g).inner) A.reverse
          (T.stop (a'+c'-1) (s.late σ.g).inner) L.span.left.reverse
          (T.stop (a'+c'-1) (s.late σ.g).outer) f.far.reverse
          (T.stop (a'+c'-1) (s.early σ.g).outer) L.span.right.reverse N
          (T.stop (a'+c'-1) ∘ (s.early σ.g).rail) (T.stop (a'+c'-1) ∘ (s.late σ.g).rail)),
        tile F f.rest (Depth.Strip.four (T.stop (a'+c'-1) (s.late σ.g).inner) A
          (T.stop (a'+c'-1) (s.early σ.g).inner) L.span.right
          (T.stop (a'+c'-1) (s.early σ.g).outer) f.far (T.stop (a'+c'-1) (s.late σ.g).outer)
          L.span.left) = f.restG ∧ (∀ t (ht : t < σ.w), i+1 < t → t+1 < j →
          _root_.Disjoint (T.fullColumn (a'+c') r' (σ.g ⟨t,ht⟩)) f.rest) ∧ Arc (T.wheel (a'+c')).rim
            (T.stop (a'+c'-1) (s.late σ.g).inner) A (T.stop (a'+c'-1) (s.early σ.g).inner) :=
      ⟨L.fork,L.graph,L.span.lower,M',marked_tile L.span L.graph L.face,short L.fork.rest rfl,
        (Arc.two (L.span.base L.cuts.outer)).1⟩
    rw [mid,right,left,ha,hb,hi',hj'] at base
    obtain ⟨f,F,A,Q,e,off,arc⟩ := base
    rw [reverse_reverse,reverse_reverse] at Q
    have turn : ∃ f' : Fork (b'.active.sheet conn) (h.sheet conn) (σ.pin false j)
        (σ.pin false i) E.O₁.reverse.reverse,
        f'.far = f.far.reverse ∧ f'.rest = f.rest ∧ f'.restG = f.restG :=
      ⟨f.flip,f.flip_far,rfl,rfl⟩
    rw [reverse_reverse] at turn
    obtain ⟨f',e₁,e₂,e₃⟩ := turn
    refine ⟨f',F,A.reverse,by rw [e₁,e₂]; exact Q,?_,by rw [e₂]; exact off,fun M m => ?_⟩
    swap
    · have t := σ.turn_lower' pos rev m
      have back : (T.wheel (a'+c')).rim ~r
          Depth.Strip.two σ.box.r σ.box.O.reverse σ.box.c M.reverse := by
        refine t.trans ?_
        have := List.isRotated_append (l := M.reverse)
          (l' := σ.box.r :: (σ.box.O.reverse ++ [σ.box.c]))
        simpa [Depth.Strip.two] using this
      rw [Arc.unique nd arc (Arc.two back).2,reverse_reverse]
    rw [e₁,e₂,e₃,← e]
    have m := Traversal.reflect (a := σ.box.c) (X := A) (b := σ.box.r) (W := E.O₀.reverse)
      (c := σ.pin false i) (Y := f.far) (d := σ.pin false j) (L := E.O₂.reverse)
    rw [reverse_reverse,reverse_reverse] at m
    exact (tile_same F f.rest m).symm
  have dec : StrictAnti (Bend.clock o₀ ∘ σ.g) := fun x y e => by
    have m : StrictAnti σ.g := by simpa [rev] using σ.sorted
    simpa only [comp_apply,clock_zero (o := o₀) rfl] using Fin.lt_def.mp (m e)
  obtain ⟨L⟩ := o.lune (q := N) b'.nest b'.mid conn (by omega) deep hr
    (s.single_dec T (by omega) (by omega) dec)
  have short : ∀ R, R = L.face → ∀ t (ht : t < σ.w), i+1 < t → t+1 < j →
      _root_.Disjoint (T.fullColumn (a'+c') r' (σ.g ⟨t,ht⟩)) R := by
    rintro _ rfl t ht it tj
    have := E.jr
    have up : StrictAnti σ.g := by simpa [rev] using σ.sorted
    exact L.short_column (by omega) (v := o₀)
      (by rw [offset_zero rfl,offset_zero rfl]
          exact up (Fin.lt_def.mpr (by rw [s.value (by omega)]; dsimp only; omega)))
      (by rw [offset_zero rfl,offset_zero rfl]
          exact up (Fin.lt_def.mpr (by rw [s.value (by omega)]; exact it)))
  obtain ⟨u,v,w⟩ := arcs_lower E pos rev
  have right : L.span.right = E.O₂ :=
    Arc.unique nd (Arc.two (L.span.east L.cuts.outer)).1 (by rw [hb,hj']; exact u)
  have left : L.span.left = E.O₀ :=
    Arc.unique nd (Arc.two (L.span.west L.cuts.outer)).1 (by rw [ha,hi']; exact w)
  have mid : L.span.after ++ T.start (a'+c') (s.late σ.g).spare ::
      (L.B ++ T.start (a'+c') (s.early σ.g).spare :: L.span.before) = E.O₁ := by
    refine Arc.unique nd (p := T.stop (a'+c'-1) (s.late σ.g).outer)
      (q := T.stop (a'+c'-1) (s.early σ.g).outer) ?_ (by rw [hi',hj']; exact v)
    refine (Arc.two (Y := L.span.left ++ T.stop (a'+c'-1) (s.early σ.g).inner ::
      (L.span.lower ++ T.stop (a'+c'-1) (s.late σ.g).inner :: L.span.right)) ?_).1
    simpa [Depth.Strip.two] using L.span.tail L.cuts.outer
  obtain ⟨M,-⟩ := L.second
  have base : ∃ (f : Fork (b'.active.sheet conn) (h.sheet conn)
      (T.stop (a'+c'-1) (s.late σ.g).outer) (T.stop (a'+c'-1) (s.early σ.g).outer)
      (L.span.after ++ T.start (a'+c') (s.late σ.g).spare ::
        (L.B ++ T.start (a'+c') (s.early σ.g).spare :: L.span.before)))
      (F : SimpleGraph V) (A : List V)
      (_ : Traversal F f.rest (T.stop (a'+c'-1) (s.early σ.g).inner) A
        (T.stop (a'+c'-1) (s.late σ.g).inner) L.span.right
        (T.stop (a'+c'-1) (s.late σ.g).outer) f.far
        (T.stop (a'+c'-1) (s.early σ.g).outer) L.span.left N
        (T.stop (a'+c'-1) ∘ (s.early σ.g).rail) (T.stop (a'+c'-1) ∘ (s.late σ.g).rail)),
      tile F f.rest (Depth.Strip.four (T.stop (a'+c'-1) (s.early σ.g).inner) A
        (T.stop (a'+c'-1) (s.late σ.g).inner) L.span.right
        (T.stop (a'+c'-1) (s.late σ.g).outer) f.far (T.stop (a'+c'-1) (s.early σ.g).outer)
        L.span.left) = f.restG ∧ (∀ t (ht : t < σ.w), i+1 < t → t+1 < j →
          _root_.Disjoint (T.fullColumn (a'+c') r' (σ.g ⟨t,ht⟩)) f.rest) ∧ Arc (T.wheel (a'+c')).rim
          (T.stop (a'+c'-1) (s.early σ.g).inner) A (T.stop (a'+c'-1) (s.late σ.g).inner) :=
    ⟨L.fork,L.graph,L.span.lower,M,marked_tile L.span L.graph L.face,short L.fork.rest rfl,
      (Arc.two (L.span.base L.cuts.outer)).1⟩
  rw [mid,right,left,ha,hb,hi',hj'] at base
  obtain ⟨f,F,A,Q,e,off,arc⟩ := base
  exact ⟨f,F,A,Q,e,off,fun M m => Arc.unique nd arc (Arc.two (σ.turn_lower pos rev m)).2⟩
end Lower
end ThreeCuts.Second
end GNRS.Flat
