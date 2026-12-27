import Proofs.Combinatorics.GNRSJoiningTurn
import Proofs.Combinatorics.GNRSTilesMeeting

/-!
# The mouths of the three parts of a second strip

Cut the second strip along two bars into a left, a middle and a right
part. Each part meets the closed disk of each wheel exactly in one arc of
that wheel. On the first wheel the arcs are read forwards. On the second
wheel the direction depends on the type of the strip.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip Function List Column Channel Tiles

variable {V : Type*} [Fintype V] {G P P' : SimpleGraph V}
  {Z K R J S : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
  {n d a c n' d' a' c' k q w₀ i j : ℕ} {U : Channel P n d} {T : Channel P' n' d'}

namespace ThreeCuts.Second
variable {b : ThreeCuts G Z K R D₀ U a c q} {b' : ThreeCuts G Z J S D₁ T a' c' q}
  (σ : b.Second b' k w₀)

/-- The strip cut along bars i and j. -/
abbrev Cut (i j : ℕ) := Division (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) σ.patch
  (σ.box.box σ.X σ.Y) σ.l (σ.l+k+1) i j σ.pin σ.bar

variable {σ} (E : σ.Cut i j)

section Sets
variable {x : V}

theorem patch_common (σ : b.Second b' k w₀) : σ.patch ⊆ b.common b' :=
  σ.inside.trans (σ.sub.trans sdiff_subset)

/-- In the disk of the first wheel the strip has only rim vertices. -/
theorem on_upper (σ : b.Second b' k w₀) (m : x ∈ σ.patch) (h : x ∈ b.active.core) :
    x ∈ (U.wheel (a+c)).rim :=
  (b.active.society_iff.mp (σ.patch_common m).1).resolve_left fun k => k h

theorem on_lower (σ : b.Second b' k w₀) (m : x ∈ σ.patch) (h : x ∈ b'.active.core) :
    x ∈ (T.wheel (a'+c')).rim :=
  (b'.active.society_iff.mp (σ.patch_common m).2).resolve_left fun k => k h

variable (dis : Disjoint K J)
include dis

theorem cores_apart (b : ThreeCuts G Z K R D₀ U a c q) (b' : ThreeCuts G Z J S D₁ T a' c' q) :
    Disjoint b.active.core b'.active.core := dis.mono (fun _ m => m.1) fun _ m => m.1

/-- A part of the strip whose rim vertices are two arcs, one on each
wheel, meets each disk in its own arc. -/
theorem split_mouth {A X Y : Set V} (σ : b.Second b' k w₀) (sub : A ⊆ σ.patch)
    (meet : A ∩ rims U T (a+c) (a'+c') = X ∪ Y)
    (hX : X ⊆ nodes (U.wheel (a+c)).rim) (hY : Y ⊆ nodes (T.wheel (a'+c')).rim) :
    b.active.core ∩ A = X ∧ A ∩ b'.active.core = Y := by
  have apart := cores_apart dis b b'
  constructor
  · ext x
    constructor
    · rintro ⟨h,m⟩
      exact (meet.subset ⟨m,.inl (σ.on_upper (sub m) h)⟩).resolve_right fun y =>
        Set.disjoint_left.mp apart h (b'.active.rim (hY y))
    exact fun m => ⟨b.active.rim (hX m),(meet.symm.subset (.inl m)).1⟩
  ext x
  constructor
  · rintro ⟨m,h⟩
    exact (meet.subset ⟨m,.inr (σ.on_lower (sub m) h)⟩).resolve_left fun y =>
      Set.disjoint_left.mp apart (b.active.rim (hX y)) h
  exact fun m => ⟨(meet.symm.subset (.inr m)).1,b'.active.rim (hY m)⟩
end Sets

/-- The three arcs of the first wheel. -/
theorem arcs_upper (pos : 0 < k) :
    Arc (U.wheel (a+c)).rim σ.box.a E.U₀ (σ.pin true i) ∧
    Arc (U.wheel (a+c)).rim (σ.pin true i) E.U₁ (σ.pin true j) ∧
    Arc (U.wheel (a+c)).rim (σ.pin true j) E.U₂ σ.box.b := by
  obtain ⟨M,_,s⟩ := σ.order
  have h := (Arc.two (σ.turn_upper pos s)).1
  have e : σ.box.U = E.U₀ ++ σ.pin true i :: (E.U₁ ++ σ.pin true j :: E.U₂) := E.upper
  rw [e] at h
  exact ⟨h.parts.1,h.parts.2.parts.1,h.parts.2.parts.2⟩

/-- The three arcs of the second wheel, for a compatible strip. -/
theorem arcs_lower (pos : 0 < k) (rev : σ.rev = true) :
    Arc (T.wheel (a'+c')).rim σ.box.c E.O₂ (σ.pin false j) ∧
    Arc (T.wheel (a'+c')).rim (σ.pin false j) E.O₁ (σ.pin false i) ∧
    Arc (T.wheel (a'+c')).rim (σ.pin false i) E.O₀ σ.box.r := by
  obtain ⟨M,_,s⟩ := σ.order'
  have h := (Arc.two (σ.turn_lower pos rev s)).1
  have e : σ.box.O = E.O₂ ++ σ.pin false j :: (E.O₁ ++ σ.pin false i :: E.O₀) := E.lower
  rw [e] at h
  exact ⟨h.parts.1,h.parts.2.parts.1,h.parts.2.parts.2⟩

/-- The three arcs of the second wheel, for a reversed strip. -/
theorem arcs_lower' (pos : 0 < k) (rev : σ.rev = false) :
    Arc (T.wheel (a'+c')).rim (σ.pin false j) E.O₂.reverse σ.box.c ∧
    Arc (T.wheel (a'+c')).rim (σ.pin false i) E.O₁.reverse (σ.pin false j) ∧
    Arc (T.wheel (a'+c')).rim σ.box.r E.O₀.reverse (σ.pin false i) := by
  obtain ⟨M,_,s⟩ := σ.order'
  have t := σ.turn_lower' pos rev s
  have h : Arc (T.wheel (a'+c')).rim.reverse σ.box.c σ.box.O σ.box.r :=
    (Arc.two (by simpa using t.reverse)).1
  have e : σ.box.O = E.O₂ ++ σ.pin false j :: (E.O₁ ++ σ.pin false i :: E.O₀) := E.lower
  rw [e] at h
  have u := h.parts.1.reverse
  have v := h.parts.2.parts.1.reverse
  have w := h.parts.2.parts.2.reverse
  rw [reverse_reverse] at u v w
  exact ⟨u,v,w⟩

/-- All arcs of the second wheel lie on its rim. -/
theorem lower_sub (pos : 0 < k) :
    nodes (Depth.segment σ.box.c E.O₂ (σ.pin false j)) ⊆ nodes (T.wheel (a'+c')).rim ∧
    nodes (Depth.segment (σ.pin false j) E.O₁ (σ.pin false i)) ⊆ nodes (T.wheel (a'+c')).rim ∧
    nodes (Depth.segment (σ.pin false i) E.O₀ σ.box.r) ⊆ nodes (T.wheel (a'+c')).rim := by
  cases rev : σ.rev
  · obtain ⟨u,v,w⟩ := arcs_lower' E pos rev
    have turn (x y : V) (X : List V) : nodes (Depth.segment x X y) =
        nodes (Depth.segment y X.reverse x) := by
      ext z; simp [Depth.segment]; tauto
    rw [turn _ _ E.O₂,turn _ _ E.O₁,turn _ _ E.O₀]
    exact ⟨u.sub,v.sub,w.sub⟩
  obtain ⟨u,v,w⟩ := arcs_lower E pos rev
  exact ⟨u.sub,v.sub,w.sub⟩

/-- The left, the middle and the right part meet both disks in arcs. -/
theorem mouths (dis : Disjoint K J) (pos : 0 < k) :
    (b.active.core ∩ E.A = nodes (Depth.segment σ.box.a E.U₀ (σ.pin true i)) ∧
      E.A ∩ b'.active.core = nodes (Depth.segment (σ.pin false i) E.O₀ σ.box.r)) ∧
    (b.active.core ∩ E.B = nodes (Depth.segment (σ.pin true i) E.U₁ (σ.pin true j)) ∧
      E.B ∩ b'.active.core = nodes (Depth.segment (σ.pin false j) E.O₁ (σ.pin false i))) ∧
    (b.active.core ∩ E.C = nodes (Depth.segment (σ.pin true j) E.U₂ σ.box.b) ∧
      E.C ∩ b'.active.core = nodes (Depth.segment σ.box.c E.O₂ (σ.pin false j))) := by
  obtain ⟨u,v,w⟩ := E.meet σ.meet
  obtain ⟨u₀,v₀,w₀⟩ := arcs_upper E pos
  obtain ⟨w₁,v₁,u₁⟩ := lower_sub E pos
  exact ⟨split_mouth dis σ E.left_sub u u₀.sub u₁,split_mouth dis σ E.middle_sub v v₀.sub v₁,
    split_mouth dis σ E.right_sub w w₀.sub w₁⟩

#print axioms patch_common
#print axioms on_upper
#print axioms on_lower
#print axioms cores_apart
#print axioms split_mouth
#print axioms arcs_upper
#print axioms arcs_lower
#print axioms arcs_lower'
#print axioms lower_sub
#print axioms mouths
end ThreeCuts.Second
end GNRS.Flat
