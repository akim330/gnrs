import Proofs.Combinatorics.GNRSJoiningBase

/-!
# The bars of the second strip in the parent

The bars were found in the residual graph of two active cuts. After the
second compression they are still connected. A bar meets the core of
either ring only in its own pin.

The columns of the parent which continue the active columns are kept by
the second compression. Among the vertices of the common society they
contain only vertices of the core of their ring. So such a column meets
no bar except the one which ends on it.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V]

/-- The lift of a double compression is the composition of two lifts. -/
theorem Shrink.twice_lift {E : SimpleGraph V} {T W K W' K' : Set V}
    (h : Shrink E T W K) (h' : Shrink (pressed E T W K) K W' K') :
    ∃ p : Press (pressed E T W K) (pressed (pressed E T W K) K W' K') K K' W',
      ∀ A, (h.twice h').lift A = h.press.lift (p.lift A) := ⟨_,fun _ => rfl⟩

namespace Paired
variable {F E₂ : SimpleGraph V} {K Z S₂ T₂ : Set V}
  {R : Set (List V)} {M₀ M₁ : List V} {n d n' d' m : ℕ} {B : Surface S₂ R m}
  {a₀ : Active E₂ T₂ Z M₀ n d} {a₁ : Active E₂ T₂ Z M₁ n' d'} {x y : V}
  {D₀ : Column.Rotation a₀.P} {D₁ : Column.Rotation a₁.P}
  {r c q k w₀ t : ℕ}
  {b : ThreeCuts (internal E₂ T₂) Z a₀.K (nodes a₀.L) D₀ a₀.U r c q}
  {b' : ThreeCuts (internal E₂ T₂) Z a₁.K (nodes a₁.L) D₁ a₁.U r c q}
  (σ : b.Second b' k w₀)

/-- A retained vertex of the society is kept. -/
theorem held_keep (sub : T₂ ⊆ K) (hx : x ∈ T₂) (h : x ∈ σ.keep) : x ∈ held K σ :=
  ⟨sub hx,fun k => k.2.2 h⟩

/-- Every vertex of a bar lies on an edge of the common society. -/
theorem bar_society (lo : σ.l < t) (hi : t < σ.l+k+1) : σ.bar t ⊆ T₂ := by
  intro z hz
  have h := σ.ladder.thread t lo hi
  obtain ⟨y,_,_,e | ⟨C,_,s⟩⟩ := touched h.conn h.left h.right h.ne hz
  · exact (left_real e).2.1
  obtain ⟨u,_,e⟩ := s.left
  exact (left_real e).2.1

theorem bar_held (sub : T₂ ⊆ K) (lo : σ.l < t) (hi : t < σ.l+k+1) :
    σ.bar t ⊆ held K σ := fun _ hz =>
  held_keep σ sub (bar_society σ lo hi hz) (σ.inside ((σ.ladder.thread t lo hi).sub hz))

/-- The bars are connected after the second compression. -/
theorem bar_conn (J : Paired F K B a₀ a₁) (tr : Shrink F K (T₂ ∩ σ.dead) (held K σ))
    (lo : σ.l < t) (hi : t < σ.l+k+1) :
    ((pressed F K (T₂ ∩ σ.dead) (held K σ)).induce (σ.bar t)).Connected := by
  have h := bar_held σ J.sub lo hi
  refine (σ.ladder.thread t lo hi).conn.mono
    (show (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)).induce (σ.bar t) ≤ _ from ?_)
  rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨ne,link⟩
  refine (pressed_iff tr.sub tr.off (h hx) (h hy)).mpr ⟨ne,?_⟩
  have real {u v : V} (e : (b.left b').Adj u v) : F.Adj u v := J.real (left_real e)
  rcases link with e | ⟨C,hC,s⟩
  · exact .inl (real e)
  obtain ⟨u,hu,e⟩ := s.left
  obtain ⟨v,hv,f⟩ := s.right
  -- The dropped piece lies on edges of the common society.
  have s' : Body (internal E₂ T₂) x y C := ⟨s.conn.mono
    (show (b.left b').induce C ≤ (internal E₂ T₂).induce C from fun _ _ e => left_real e),
    ⟨u,hu,left_real e⟩,⟨v,hv,left_real f⟩⟩
  have cell := body_live s'
  exact .inr ⟨C,fun z hz => ⟨⟨J.sub (cell hz),fun w => (hC hz).1.2 w.2⟩,
      fun g => g.2 ⟨cell hz,(hC hz).1.1,(hC hz).2⟩⟩,
    s.conn.mono (show (b.left b').induce C ≤ F.induce C from fun _ _ e => real e),
    ⟨u,hu,real e⟩,⟨v,hv,real f⟩⟩

/-- On the two cores a bar has only its two pins. -/
theorem bar_pins (lo : σ.l < t) (hi : t < σ.l+k+1) (hx : x ∈ σ.bar t)
    (core : x ∈ b.active.core ∪ b'.active.core) : x = σ.pin true t ∨ x = σ.pin false t := by
  have h := σ.ladder.thread t lo hi
  have rim := common_off (σ.sub (σ.inside (h.sub hx))).1 core
  refine h.ends x hx ?_
  change x ∈ nodes (σ.box.patch σ.X σ.Y)
  rw [σ.box.patch_nodes]
  exact .inl (σ.meet.subset ⟨h.sub hx,rim⟩)

theorem pin_first (ht : t < σ.w) : σ.pin true t = a₀.U.stop (r+c-1) (σ.f ⟨t,ht⟩) :=
  σ.upper.eq ⟨t,ht⟩

theorem pin_second (ht : t < σ.w) : σ.pin false t = a₁.U.stop (r+c-1) (σ.g ⟨t,ht⟩) :=
  σ.lower.eq ⟨t,ht⟩

theorem first_core (ht : t < σ.w) : σ.pin true t ∈ b.active.core := by
  have p := b.pos
  have q := b.depth
  rw [pin_first σ ht]
  exact b.active.rim (a₀.U.stop_rim (by omega) (by omega) _)

theorem second_core (ht : t < σ.w) : σ.pin false t ∈ b'.active.core := by
  have p := b'.pos
  have q := b'.depth
  rw [pin_second σ ht]
  exact b'.active.rim (a₁.U.stop_rim (by omega) (by omega) _)

theorem bar_first (dis : Disjoint a₀.K a₁.K) (lo : σ.l < t) (hi : t < σ.l+k+1)
    (hx : x ∈ σ.bar t) (core : x ∈ b.active.core) : x = σ.pin true t := by
  refine (bar_pins σ lo hi hx (.inl core)).resolve_right ?_
  rintro rfl
  exact Set.disjoint_left.mp dis core.1 (second_core σ (by have := σ.last; omega)).1

theorem bar_second (dis : Disjoint a₀.K a₁.K) (lo : σ.l < t) (hi : t < σ.l+k+1)
    (hx : x ∈ σ.bar t) (core : x ∈ b'.active.core) : x = σ.pin false t := by
  refine (bar_pins σ lo hi hx (.inr core)).resolve_left ?_
  rintro rfl
  exact Set.disjoint_left.mp dis (first_core σ (by have := σ.last; omega)).1 core.1

/-- A set of the parent which has only core vertices in the society is
kept entirely. -/
theorem held_core {A : Set V} (sub : A ⊆ K)
    (core : A ∩ T₂ ⊆ b.active.core ∪ b'.active.core) : A ⊆ held K σ :=
  fun _ hx => ⟨sub hx,fun k => dropped_off σ k.2.1 k.2.2 (core ⟨hx,k.1⟩)⟩

#print axioms Shrink.twice_lift
#print axioms held_keep
#print axioms bar_society
#print axioms bar_held
#print axioms bar_conn
#print axioms bar_pins
#print axioms pin_first
#print axioms pin_second
#print axioms first_core
#print axioms second_core
#print axioms bar_first
#print axioms bar_second
#print axioms held_core
end Paired
end GNRS.Tiles
