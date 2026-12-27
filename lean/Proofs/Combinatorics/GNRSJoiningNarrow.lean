module

public import Proofs.Combinatorics.GNRSJoiningMouth
public import Proofs.Combinatorics.GNRSGluingNarrow

/-!
# A second strip whose two ends are paths

The outermost two bars of the second strip are given up. The ends of the
remaining strip are then paths of the compressed graph between the two
rings. The chosen chords and the kept and deleted vertices do not change.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Strip Function List Column Channel Tiles Depth.Strip

variable {V : Type*} [Fintype V] {G P P' : SimpleGraph V}
  {Z K R J S : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
  {n d a c n' d' a' c' k q w₀ : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
variable {b : ThreeCuts G Z K R D₀ U a c q} {b' : ThreeCuts G Z J S D₁ T a' c' q}

namespace ThreeCuts.Second

/-- The compressed graph between the two rings. -/
abbrev net (σ : b.Second b' k w₀) : SimpleGraph V :=
  torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)

/-- The two ends of the strip are paths of the compressed graph. -/
structure Framed (σ : b.Second b' k w₀) : Prop where
  right : Line σ.net σ.box.b σ.box.c (Depth.segment σ.box.b σ.X σ.box.c)
  left : Line σ.net σ.box.r σ.box.a (Depth.segment σ.box.r σ.Y σ.box.a)

theorem inner (σ : b.Second b' (k+2) w₀) : ∃ σ' : b.Second b' k w₀, σ'.Framed ∧
    σ'.dead = σ.dead ∧ σ'.keep = σ.keep ∧ σ'.patch ⊆ σ.patch := by
  let s : Rung σ.net σ.keep (rims U T (a+c) (a'+c')) σ.l (k+2) σ.pin σ.bar :=
    { box := σ.box, T := σ.patch, X := σ.X, Y := σ.Y, ladder := σ.ladder, sub := σ.inside
      meet := σ.meet, exit := σ.exit, a := σ.atA, b := σ.atB, c := σ.atC, r := σ.atR }
  obtain ⟨s',U₀,U₂,O₀,O₂,sub,up,low,right,left⟩ := s.inner
  have last := σ.last
  obtain ⟨M,pm,hm⟩ := σ.order
  obtain ⟨N,pn,hn⟩ := σ.order'
  have up : σ.box.U = U₀ ++ s'.box.a :: (s'.box.U ++ s'.box.b :: U₂) := up
  have low : σ.box.O = O₂ ++ s'.box.c :: (s'.box.O ++ s'.box.r :: O₀) := low
  refine ⟨{ σ with
    l := σ.l+1
    pos := by omega
    last := by omega
    box := s'.box
    patch := s'.T
    X := s'.X
    Y := s'.Y
    ladder := s'.ladder
    inside := s'.sub
    meet := s'.meet
    exit := s'.exit
    atA := s'.a
    atB := s'.b
    atC := s'.c
    atR := s'.r
    order := ⟨U₂ ++ σ.box.b :: (M ++ σ.box.a :: U₀),by simp,hm.trans (.inl ?_)⟩
    order' := ⟨O₀ ++ σ.box.r :: (N ++ σ.box.c :: O₂),by simp,hn.trans (.inl ?_)⟩ },
    ⟨right,left⟩,rfl,rfl,sub⟩
  · rw [up]
    have := List.isRotated_append (l := σ.box.a :: U₀)
      (l' := s'.box.a :: (s'.box.U ++ s'.box.b :: (U₂ ++ σ.box.b :: M)))
    simpa [Depth.Strip.two] using this
  rw [low]
  have := List.isRotated_append (l := σ.box.c :: O₂)
    (l' := s'.box.c :: (s'.box.O ++ s'.box.r :: (O₀ ++ σ.box.r :: N)))
  simpa [Depth.Strip.two] using this
end ThreeCuts.Second
end GNRS.Flat
