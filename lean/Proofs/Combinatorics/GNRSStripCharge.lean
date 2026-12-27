import Proofs.Combinatorics.GNRSStripRestore

/-!
# Charging only deletions attached to the chosen window

Keep the initial screening set for the separation arguments but
actually delete only vertices touching the retained area. The
compressed interiors, the strip, and its interior bar traces can
remain literally unchanged.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S R A T : Set V}
    {Z : Finset V} {p w h k q t a b : ℕ} {M : Belt G S p w h k} {m : Marks M R}
    {i : Fin q} {W : Blocks w q} {d : Corners V} {X Y : List V} {F : Set (List V)}

/-- All discarded interiors as well as the strip itself belong
to the original area. -/
theorem Piece.charge [Finite V]
    (e : Piece G (S \ (Z : Set V)) (M.area W i Z) d A T X Y F)
    (u : M.Quiet W Z i) (l : Label m (W.left i-1) a b (W.right i+1) d)
    (g : m.Intact a b d Z A T X Y) :
    ∃ B, Insert G S R (M.pay W Z i) d B T X Y F ∧
      m.Intact a b d (M.pay W Z i) B T X Y ∧
      T ∪ ((S \ (M.pay W Z i : Set V)) \ B) ⊆ M.area W i Z := by
  let Q := S \ (M.pay W Z i : Set V)
  let P := S \ (Z : Set V)
  let B := A ∪ (Q \ P)
  have x := e.insert u l
  have y := e.restore (M.saved W Z i) (M.no_return W Z i)
  refine ⟨B,⟨?_,y.inside,y.small,y.disk,x.meet⟩,?_,union_subset e.within y.deleted⟩
  · intro w h
    by_cases z : w ∈ Z
    · exact .inr ⟨⟨m.rim_sub h.1,h.2⟩,fun a => a.2 z⟩
    exact .inl (x.retain ⟨h.1,z⟩)
  have same : Q \ B = P \ A := Piece.same (M.saved W Z i)
  unfold Marks.Intact
  rw [show (S \ (M.pay W Z i : Set V)) \ B = _ from same]
  exact g

/-- The supporting areas are defined using the common screening
set. Only the smaller set pay occurs in the chosen disk theorem. -/
structure Charged (m : Marks M R) (W : Blocks w q) (Z : Finset V) (i : Fin q)
    (t x : ℕ) (d : Corners V) (A T : Set V) (X Y : List V) (F : Set (List V)) : Prop where
  small : Z.card ≤ 2*Mesh.jumpCost p
  flanked : M.Flanked W Z i
  chosen : Chosen m t (W.left i-1) x (W.right i+1) (M.pay W Z i) d A T X Y F
  inside : T ∪ ((S \ (M.pay W Z i : Set V)) \ A) ⊆ M.area W i Z

variable {K J : Set V}
    {n n' d₀ d' a' c c' : ℕ}
    {U : Channel G n d₀} {s : Survey U S K a c}
    {T' : Channel G n' d'} {z : Survey T' S J a' c'}
    {o : Fin n} {f : Fin w → Fin n} {rev : Bool}
    {b' : Fin n'} {g : Fin w → Fin n'}

theorem Joined.charge [Finite V] (j : Joined s z m o b' f g rev)
    (t : ℕ) (wide : guardedWidth p t ≤ w)
    (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ Z i x d A T X Y F, Charged m (guarded t wide) Z i t x d A T X Y F := by
  let W := guarded t wide
  let D := fun i => heldPart U a c o f W i ∪ heldPart T' a' c' b' g W i
  obtain ⟨Z,i,small,off,flanked⟩ :=
    M.witnesses W D (fun _ _ ne => j.reserved W ne) le_rfl excluded
  let x := W.left i+4
  have pos : Position W i x (x+t+1) := by
    constructor <;> dsimp only [x,W,guarded] <;> omega
  have q := flanked.toQuiet
  obtain ⟨collar⟩ := j.collars q (by simp only [W,guarded,Blocks.base]; omega)
    (by simp only [W,guarded,Blocks.count]; omega) off
  obtain ⟨d,l⟩ := pos.label m
  obtain ⟨A,T,X,Y,F,e,bars⟩ := m.intact_piece q pos l (collar.clear q)
  obtain ⟨B,h,g,u⟩ := e.charge q l bars
  have := W.start i
  have := W.stop i
  exact ⟨Z,i,x,d,B,T,X,Y,F,small,flanked,
    ⟨(Finset.card_le_card (M.paid W Z i)).trans small,by change 0 < W.left i-1; omega,by change W.right i+1+1 < w; omega,l,h,g⟩,u⟩

#print axioms Piece.charge
#print axioms Charged
#print axioms Joined.charge
end GNRS.Strip
