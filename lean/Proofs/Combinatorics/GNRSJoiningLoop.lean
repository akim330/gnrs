import Proofs.Combinatorics.GNRSJoiningEnds
import Proofs.Combinatorics.GNRSChannelRingAround

/-!
# One ring around a second strip

The long sectors of the two annuli and the left and right parts of the
strip close up to one annulus. Its rows run through both annuli and both
parts of the strip. Its columns are consecutive columns of the first
annulus, with their old rows. The same statement holds for a compatible
and for a reversed strip.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Strip Function List Column Channel Channel.Fan Tiles Depth.Strip

/-- The part of a column beyond a row does not return to that row. -/
theorem path_off {V : Type*} {P : SimpleGraph V} {n d v t r : ℕ} (U : Channel P n d)
    (vt : v < t) (tr : t ≤ r) (rd : r ≤ d) (u : Fin n) :
    Disjoint (U.privatePath t r u) (nodes (U.wheel v).rim) := by
  apply Set.disjoint_left.mpr
  rintro z (rfl|⟨x,tx,xr,m|m⟩) w
  · exact Set.disjoint_left.mp (U.apart r rd v (by omega) (by omega))
      (U.stop_rim (by omega) rd u) w
  · exact Set.disjoint_left.mp (U.apart x (by omega) v (by omega) (by omega))
      ((U.wheel x).sub u m) w
  exact Set.disjoint_left.mp (U.clear x (by omega) u v (by omega)) m w

/-- The perimeter of a part of the strip in the two readings used by the
rails which enter it. -/
theorem corners_left {V : Type*} (c : Corners V) : Depth.Surface.Same (four c.a c.N.reverse c.r
    c.O.reverse c.c c.W.reverse c.b c.U.reverse) c.rim := by
  have m := Traversal.reflect (a := c.a) (X := c.N.reverse) (b := c.r) (W := c.O.reverse)
    (c := c.c) (Y := c.W.reverse) (d := c.b) (L := c.U.reverse)
  simp only [reverse_reverse] at m
  exact m.trans (.inl Ladder.far_turn.symm)

theorem corners_right {V : Type*} (c : Corners V) : Depth.Surface.Same (four c.c c.W.reverse c.b
    c.U.reverse c.a c.N.reverse c.r c.O.reverse) c.rim := by
  have m := Traversal.reflect (a := c.c) (X := c.W.reverse) (b := c.b) (W := c.U.reverse)
    (c := c.a) (Y := c.N.reverse) (d := c.r) (L := c.O.reverse)
  simp only [reverse_reverse] at m
  exact m.trans (.inl Ladder.turn.symm)

variable {V : Type*} [Fintype V] {G P P' : SimpleGraph V}
  {Z K R J S : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
  {n d a c n' d' a' c' k q w₀ i j N r r' : ℕ} {U : Channel P n d} {T : Channel P' n' d'}

namespace ThreeCuts.Second
variable {b : ThreeCuts G Z K R D₀ U a c q} {b' : ThreeCuts G Z J S D₁ T a' c' q}
  {σ : b.Second b' k w₀}
  {h : Halo G Z K R D₀ (U.wheel r).rim} {conn : Biconnected P K}
  {h' : Halo G Z J S D₁ (T.wheel r').rim} {conn' : Biconnected P' J}

/-- The two forks at the ends of the middle strip. -/
abbrev First (E : σ.Cut i j) (h : Halo G Z K R D₀ (U.wheel r).rim) (conn : Biconnected P K) :=
  Fork (b.active.sheet conn) (h.sheet conn) (σ.pin true i) (σ.pin true j) E.U₁
abbrev Last (E : σ.Cut i j) (h' : Halo G Z J S D₁ (T.wheel r').rim)
    (conn' : Biconnected P' J) :=
  Fork (b'.active.sheet conn') (h'.sheet conn') (σ.pin false j) (σ.pin false i) E.O₁

variable (E : σ.Cut i j) (f : First E h conn) (f' : Last E h' conn')

/-- The vertices, the graph and the inner rim of the new ring. -/
def loopSet : Set V := f.rest ∪ E.A ∪ f'.rest ∪ E.C
def loopGraph : SimpleGraph V :=
  f.restG ⊔ tile (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) E.A E.leftBox.rim ⊔
    f'.restG ⊔ tile (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) E.C E.rightBox.rim
def loopRim : List V := two (σ.pin false j)
  (f'.far ++ σ.pin false i :: (E.P.reverse ++ σ.pin true i :: f.far)) (σ.pin true j) E.Q

variable {E f f'}

omit E f' in
theorem rest_core {E : σ.Cut i j} (f : First E h conn) : f.rest ⊆ b.active.core := fun _ m =>
  (f.cover.subset (.inr m)).1

omit E f in
theorem rest_core' {E : σ.Cut i j} (f' : Last E h' conn') : f'.rest ⊆ b'.active.core :=
  fun _ m => (f'.cover.subset (.inr m)).1

/-- The ring, its first rim, and the channel in it. -/
theorem loop (dis : Disjoint K J) (s : Selection σ.w σ.l i j (σ.l+k+1) N)
    (pos : 0 < k) (hN : 0 < N) {w m : ℕ} (hw : 4 ≤ w)
    (L : Lune b.active h conn (s.late σ.f).spare N (s.late σ.f) (s.early σ.f))
    (lo : offset (s.late σ.f).spare (s.late σ.f).inner < m)
    (hi : m+w ≤ offset (s.late σ.f).spare (s.early σ.f).inner)
    (o : Oriented T r' h') (deep : a'+c'+N < r') (hr : r' < d') (E : σ.Cut i j)
    (conn' : Biconnected P' J) :
    ∃ (f : First E h conn) (f' : Last E h' conn') (A A' : List V),
      (∀ M, Depth.Surface.Same (U.wheel (a+c)).rim (two σ.box.a σ.box.U σ.box.b M) → A = M) ∧
      (∀ M, Depth.Surface.Same (T.wheel (a'+c')).rim (two σ.box.c σ.box.O σ.box.r M) → A' = M) ∧
      (∀ t (ht : t < σ.w), i+1 < t → t+1 < j →
        _root_.Disjoint (U.fullColumn (a+c) r (σ.f ⟨t,ht⟩)) f.rest ∧
        _root_.Disjoint (T.fullColumn (a'+c') r' (σ.g ⟨t,ht⟩)) f'.rest) ∧
      Ring (loopGraph E f f') (loopSet E f f')
        (two σ.box.b ((A ++ σ.box.a :: σ.Y.reverse) ++ σ.box.r :: A') σ.box.c
          σ.X.reverse) (loopRim E f f') ∧
      Biconnected (loopGraph E f f') (loopSet E f f') ∧
      ∃ C : Channel (loopGraph E f f') w N,
        Crossing C (loopSet E f f')
          (nodes (two σ.box.b ((A ++ σ.box.a :: σ.Y.reverse) ++ σ.box.r :: A') σ.box.c
            σ.X.reverse)) (nodes (loopRim E f f')) ∧
        C.start = (fun v u => U.start (a+c+v) (pick (s.late σ.f).spare m u)) ∧
        C.stop = (fun v u => U.stop (a+c+v) (pick (s.late σ.f).spare m u)) ∧
        C.mid = (fun v u => U.mid (a+c+v) (pick (s.late σ.f).spare m u)) ∧
        ∀ v ≤ N, (∀ t, v < t → a+c+t ≤ r → ∀ u,
            Disjoint (U.privatePath (a+c+t) r u) (nodes (C.wheel v).rim)) ∧
          ∀ u, (U.wheel (a+c+v)).block (pick (s.late σ.f).spare m u) <+:
            (C.wheel v).block u := by
  obtain ⟨f,A,M,sh,arc,safe,low,bl,st,sp,md⟩ := upper_end E s pos hN hw L lo hi
  obtain ⟨f',F,A',Q,eq,sh',arc'⟩ := lower_end E s (conn := conn') pos o deep hr
  obtain ⟨X,tx⟩ := s.left_in σ.upper σ.lower E.left
  obtain ⟨Y,ty⟩ := s.right_in σ.upper σ.lower E.right
  obtain ⟨⟨l₁,l₂⟩,-,⟨r₁,r₂⟩⟩ := mouths E dis pos
  have cores := cores_apart dis b b'
  have one : f.rest ∩ E.A = nodes (Depth.segment σ.box.a E.U₀ (σ.pin true i)) :=
    Set.Subset.antisymm (fun _ m => l₁.subset ⟨rest_core f m.1,m.2⟩)
      fun _ m => ⟨M.rails.right m,(l₁.symm.subset m).2⟩
  have two' : E.A ∩ f'.rest = nodes (Depth.segment σ.box.r E.O₀.reverse (σ.pin false i)) := by
    rw [Fork.segment_back]
    refine Set.Subset.antisymm (fun _ m => l₂.subset ⟨m.1,rest_core' f' m.2⟩)
      fun _ m => ⟨(l₂.symm.subset m).1,Q.rails.left m⟩
  have three : f'.rest ∩ E.C = nodes (Depth.segment σ.box.c E.O₂ (σ.pin false j)) :=
    Set.Subset.antisymm (fun _ m => r₂.subset ⟨m.2,rest_core' f' m.1⟩)
      fun _ m => ⟨Q.rails.right m,(r₂.symm.subset m).1⟩
  have four' : f.rest ∩ E.C = nodes (Depth.segment (σ.pin true j) E.U₂ σ.box.b) :=
    Set.Subset.antisymm (fun _ m => r₁.subset ⟨rest_core f m.1,m.2⟩)
      fun _ m => ⟨M.rails.left m,(r₁.symm.subset m).2⟩
  have Q' : ∃ Q' : Traversal F f'.rest σ.box.r A' σ.box.c E.O₂ (σ.pin false j) f'.far
      (σ.pin false i) E.O₀.reverse.reverse N (T.stop (a'+c'-1) ∘ (s.early σ.g).rail)
        (T.stop (a'+c'-1) ∘ (s.late σ.g).rail), True := by
    rw [reverse_reverse]; exact ⟨Q,trivial⟩
  obtain ⟨Q',-⟩ := Q'
  have t := M.around_four safe X Q' Y tx ty one two' three four'
    (cores.mono (rest_core f) (rest_core' f')) E.apart
  -- The four tiles are those of the definition.
  have g₁ : tile (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) E.A
      (four σ.box.a σ.Y.reverse σ.box.r E.O₀.reverse (σ.pin false i) E.P.reverse
        (σ.pin true i) E.U₀.reverse) =
      tile (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) E.A E.leftBox.rim :=
    tile_same _ _ (corners_left E.leftBox)
  have g₂ : tile (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) E.C
      (four σ.box.c σ.X.reverse σ.box.b E.U₂.reverse (σ.pin true j) E.Q.reverse.reverse
        (σ.pin false j) E.O₂.reverse) =
      tile (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) E.C E.rightBox.rim :=
    tile_same _ _ (corners_right E.rightBox)
  -- Later parts of a column meet neither the strip nor the second annulus.
  have clear : ∀ v ≤ N, ∀ t, v < t → a+c+t ≤ r → ∀ u, Disjoint (U.privatePath (a+c+t) r u)
      (nodes (M.rails.path v) ∪ nodes (X.rails.path v) ∪ nodes (Q'.rails.path v) ∪
        nodes (Y.rails.path v)) := by
    intro v hv t vt tr u
    have p := b.pos
    have rd := L.high
    have core : U.privatePath (a+c+t) r u ⊆ b.active.core := by
      rintro z (rfl|z')
      · exact b.mid.behind b.nest (by omega) (by omega) (by omega) (U.stop_rim (by omega) rd.le u)
      exact b.mid.after_core b.nest (by omega) rd.le u ⟨_,by have := z'.choose_spec.1; omega,
        z'.choose_spec.2⟩
    have off : Disjoint (U.privatePath (a+c+t) r u) (nodes (U.wheel (a+c)).rim) :=
      path_off U (by omega) (by omega) rd.le u
    have strip {W : Set V} (sub : W ⊆ σ.patch) : Disjoint (U.privatePath (a+c+t) r u) W :=
      Set.disjoint_left.mpr fun z m w => Set.disjoint_left.mp off m (σ.on_upper (sub w) (core m))
    refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨Set.disjoint_union_right.mpr ⟨low v hv t vt tr u,?_⟩,?_⟩,?_⟩
    · exact strip ((X.rails.sub v hv).trans E.left_sub)
    · exact cores.mono core ((Q'.rails.sub v hv).trans (rest_core' f'))
    exact strip ((Y.rails.sub v hv).trans E.right_sub)
  have gr : loopGraph E f f' = f.restG ⊔
      tile (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) E.A
        (four σ.box.a σ.Y.reverse σ.box.r E.O₀.reverse (σ.pin false i) E.P.reverse
          (σ.pin true i) E.U₀.reverse) ⊔
      tile F f'.rest (four σ.box.r A' σ.box.c E.O₂ (σ.pin false j) f'.far (σ.pin false i)
        E.O₀.reverse.reverse) ⊔
      tile (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) E.C
        (four σ.box.c σ.X.reverse σ.box.b E.U₂.reverse (σ.pin true j) E.Q.reverse.reverse
          (σ.pin false j) E.O₂.reverse) := by
    rw [g₁,g₂,reverse_reverse E.O₀,eq]
    rfl
  refine ⟨f,f',A,A',fun M m => Arc.unique (U.wheel (a+c)).neat arc
    (Arc.two (σ.turn_upper pos m)).2,arc',
    fun t ht it tj => ⟨sh t ht it tj,sh' t ht it tj⟩,?_⟩
  have rim : loopRim E f f' = two (σ.pin false j)
      (f'.far ++ σ.pin false i :: (E.P.reverse ++ σ.pin true i :: f.far)) (σ.pin true j)
      E.Q.reverse.reverse := by rw [reverse_reverse]; rfl
  rw [gr,rim]
  obtain ⟨x,y,C,z,s₁,s₂,s₃,l⟩ := t
  refine ⟨x,y,C,z,s₁.trans st,s₂.trans sp,s₃.trans md,
    fun v hv => ⟨fun t vt tr u => ?_,fun u => bl v hv u ▸ (l v hv).2 u⟩⟩
  exact (clear v hv t vt tr u).mono_right (l v hv).1.subset

#print axioms rest_core
#print axioms rest_core'
#print axioms corners_left
#print axioms corners_right
#print axioms path_off
#print axioms loop
end ThreeCuts.Second
end GNRS.Flat
