import Proofs.Combinatorics.GNRSJoiningSecond
import Proofs.Combinatorics.GNRSSurgeryShapeStages
import Proofs.Combinatorics.GNRSExtractingPress

/-!
# The second compression of the cell

The two rings lie on one society T₂ inside the compressed cell K. The
second strip was found in the residual graph of two active cuts. Delete
its paid vertices and drop the pieces of the common society which it does
not retain. Everything outside the two cuts is kept. This is again a
compression in the sense of `Shrink`, with at most three attachments for
each dropped piece.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V] {F E₂ : SimpleGraph V} {K Z S₂ T₂ : Set V}
  {R : Set (List V)} {M₀ M₁ : List V} {n d n' d' m : ℕ} {B : Surface S₂ R m}
  {a₀ : Active E₂ T₂ Z M₀ n d} {a₁ : Active E₂ T₂ Z M₁ n' d'} {x y : V}

/-- Two rings on a common society T₂ of the cell K with graph F. The
rest of the cell lies on the surface B. -/
structure Paired (F : SimpleGraph V) (K : Set V) (B : Surface S₂ R m)
    (a₀ : Active E₂ T₂ Z M₀ n d) (a₁ : Active E₂ T₂ Z M₁ n' d') : Prop where
  sub : T₂ ⊆ K
  cover : K ⊆ S₂ ∪ T₂
  meet : S₂ ∩ T₂ = nodes M₀ ∪ nodes M₁
  edges : ∀ x ∈ K, ∀ y ∈ K, F.Adj x y → B.Edge x y ∨ x ∈ T₂ ∧ y ∈ T₂ ∧ E₂.Adj x y
  real : internal E₂ T₂ ≤ F
  live : ∀ ⦃x y⦄, F.Adj x y → x ∉ Z
  dis : Disjoint a₀.K a₁.K

/-- The state after the first strip is of this kind. -/
theorem Twin.joint {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V}
    {i : Fin q} {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
    {D : Column.Rotation a.P} {c e : ℕ}
    {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
    {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    {W K : Set V} {ℓ n₁ d₁ : ℕ} (tw : Twin a A h g W K ℓ n₁ d₁)
    (live : ∀ ⦃x y⦄, (pressed E T W K).Adj x y → x ∉ Z ∪ W) :
    Paired (pressed E T W K) K tw.surf (tw.act 0) (tw.act 1) where
  sub := tw.step.sub
  cover := fun x m => (tw.step.cover m).resolve_right (fun h => h.elim)
  meet := by
    rw [tw.window.meet]
    ext x
    simp [exposed,Fin.exists_fin_two]
  edges := fun x hx y hy e => tw.step.edges x ⟨hx,fun h => h.elim⟩ y ⟨hy,fun h => h.elim⟩ e
  real := (tw.place 0).edges
  live := live
  dis := tw.dis

namespace Paired
variable (J : Paired F K B a₀ a₁) {D₀ : Column.Rotation a₀.P} {D₁ : Column.Rotation a₁.P}
  {r c q k w₀ : ℕ}
  {b : ThreeCuts (internal E₂ T₂) Z a₀.K (nodes a₀.L) D₀ a₀.U r c q}
  {b' : ThreeCuts (internal E₂ T₂) Z a₁.K (nodes a₁.L) D₁ a₁.U r c q}
include J

/-- The bare rims lie in the disks of the active cuts. -/
theorem bare (b : ThreeCuts (internal E₂ T₂) Z a₀.K (nodes a₀.L) D₀ a₀.U r c q)
    (b' : ThreeCuts (internal E₂ T₂) Z a₁.K (nodes a₁.L) D₁ a₁.U r c q) :
    S₂ ∩ T₂ ⊆ b.active.core ∪ b'.active.core := by
  have p := b.pos
  have t := b.depth
  have t' := b'.depth
  rw [J.meet]
  exact Set.union_subset_union
    (a₀.crossing.inside a₀.ring (by omega) (by omega) b.active)
    (a₁.crossing.inside a₁.ring (by omega) (by omega) b'.active)

/-- A vertex off both disks has only edges of the residual graph. -/
theorem residual_step (hx : x ∈ T₂) (off : x ∉ b.active.core ∪ b'.active.core)
    (hy : y ∈ K) (e : F.Adj x y) : y ∈ T₂ ∧ (b.left b').Adj x y := by
  rcases J.edges x (J.sub hx) y hy e with s | ⟨_,ty,s⟩
  · exact (off (J.bare b b' ⟨B.first s,hx⟩)).elim
  have i : (internal E₂ T₂).Adj x y := ⟨s,hx,ty⟩
  have zx := J.live e
  have zy := J.live e.symm
  exact ⟨ty,b.active.outside_edge (fun h => off (.inl h)) i zx zy,
    b'.active.outside_edge (fun h => off (.inr h)) i zx zy⟩

omit J in
theorem left_real (e : (b.left b').Adj x y) : (internal E₂ T₂).Adj x y := e.1.1.1

/-- The vertices kept by the second compression. -/
def held (K : Set V) (σ : b.Second b' k w₀) : Set V := K \ (T₂ ∩ (b.common b' \ σ.keep))

omit J in
theorem common_off (hx : x ∈ b.common b') (core : x ∈ b.active.core ∪ b'.active.core) :
    x ∈ ThreeCuts.rims a₀.U a₁.U (r+c) (r+c) := by
  rcases core with h | h
  · exact .inl ((b.active.society_iff.mp hx.1).resolve_left fun k => k h)
  exact .inr ((b'.active.society_iff.mp hx.2).resolve_left fun k => k h)

omit J in
/-- A vertex which is not retained lies off both disks. -/
theorem dropped_off (σ : b.Second b' k w₀) (hx : x ∈ b.common b') (out : x ∉ σ.keep) :
    x ∉ b.active.core ∪ b'.active.core := fun h => out (σ.retain (common_off hx h))

theorem shrink (σ : b.Second b' k w₀) :
    Shrink F K (T₂ ∩ σ.dead) (held K σ) := by
  refine ⟨fun _ m => J.sub m.1,Set.sdiff_subset,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨_,h⟩ ⟨t,w⟩
    exact h ⟨t,σ.paid w,fun k => (σ.sub k).2 w⟩
  intro P sub conn
  have mem : ∀ x ∈ P, x ∈ T₂ ∩ (b.common b' \ σ.keep) := fun x m =>
    by_contra fun h => (sub m).2 ⟨(sub m).1,h⟩
  by_cases meet : (P ∩ σ.dead).Nonempty
  · -- A deleted vertex has no edges, so it is the whole piece.
    obtain ⟨z,hz,w⟩ := meet
    have gone : ∀ v, ¬ (internal F (K \ (T₂ ∩ σ.dead))).Adj z v := fun v e =>
      e.2.1.2 ⟨(mem z hz).1,w⟩
    have none : ports (internal F (K \ (T₂ ∩ σ.dead))) (held K σ) P = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨_,y,hy,adj⟩
      have eq : y = z := by
        by_contra ne
        obtain ⟨v,_,f⟩ := touched conn hy hz ne hz
        exact gone v f
      exact gone x (eq ▸ adj.symm)
    rw [none,Set.ncard_empty]
    omega
  have step : ∀ x ∈ P, ∀ y, (internal F (K \ (T₂ ∩ σ.dead))).Adj x y →
      y ∈ T₂ ∧ (b.left b').Adj x y := fun x m y e =>
    J.residual_step (mem x m).1 (dropped_off σ (mem x m).2.1 (mem x m).2.2) e.2.2.1 e.1
  refine (Set.ncard_le_ncard ?_).trans (σ.few P
    (fun x m => ⟨⟨(mem x m).2.1,fun w => meet ⟨x,m,w⟩⟩,(mem x m).2.2⟩)
    (conn.mono fun u v e => (step _ u.property _ e).2))
  rintro x ⟨hx,y,hy,e⟩
  have s := step y hy x e.symm
  have soc : x ∈ b.common b' := ⟨b.active.before s.2.1.symm,b'.active.before s.2.2.symm⟩
  refine ⟨?_,y,hy,s.2.symm⟩
  by_contra out
  exact hx.2 ⟨s.1,soc,out⟩

#print axioms Twin.joint
#print axioms residual_step
#print axioms shrink
end Paired
end GNRS.Tiles
