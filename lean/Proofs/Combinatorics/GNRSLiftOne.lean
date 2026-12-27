import Proofs.Combinatorics.GNRSLiftInside
import Proofs.Combinatorics.GNRSLiftNormal
import Proofs.Combinatorics.GNRSGrowState

/-!
# A recorded surface pattern and nested crosses in two children

If a child has g successive surface patterns, rotate them so that they
are read from its first column, and push them out to the parent. The
recorded pattern comes after all of them, so the parent has g+1.

If one child has a cross and the other has u nested crosses, rotate the
latter in the same way and push both out. The parallel chords only fix
the order of the two children. The parent has u+1 nested crosses.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Rotate

universe u
variable {V : Type u} [Fintype V] {E E' E₁ E₂ G : SimpleGraph V} {M M' M₁ M₂ : List V}
  {T T' T₁ T₂ Z Z' Z₁ Z₂ K W : Set V} {n d n' d' n₁ d₁ n₂ d₂ r e s m g κ u ℓ : ℕ}

/-- Marks of a relabelled family lie in the range of the map. -/
theorem marked_range {N : Family n'} {f : Fin n' → Fin n} {x : Fin n}
    (h : Marked (relabel f N) x) : ∃ i, f i = x := by
  obtain ⟨i,_,e⟩ := marked_relabel.mp h
  exact ⟨i,e⟩

/-- The first field of `Descent`. -/
theorem Recorded.descend {a : Active E T Z M n d} {p : Press (internal E T) G T K W}
    {a' : Active E' T' Z' M' n' d'} {f : Fin n' → Fin n} {D : Column.Rotation a.P}
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    (h : Recorded a p a' f r e l κ) (pos : 0 < n') (few : 4*κ*g ≤ m) (wide : 2*m ≤ n')
    (deep : rotateDepth m < s) (es : e+s ≤ d) (c : a.Cuts D) (o : Oriented a.U e l)
    (no : a.Free s (Thick κ (g+1))) : a'.Free s (Thick κ g) := by
  intro b hb bs bad
  have w := h.child
  have room := w.room
  obtain ⟨N,B,v,mN,hN,mono,after,RN,aside⟩ := h.pattern
  obtain ⟨F,C,mF,⟨S⟩,RF,cov⟩ := w.push p o (by omega) (by omega) (by omega)
    (bad.thick pos few wide hb le_rfl (by omega))
  have rides := Rides.of_strictMono mono F pos
  obtain ⟨S'⟩ := rides.successive_at ⟨S⟩
  have order : ∀ x y, Marked (relabel f F) x → Marked N y → clock v x < clock v y := by
    intro x y hx hy
    obtain ⟨i,rfl⟩ := marked_range hx
    exact after i y hy
  refine no e (by omega) es ⟨D,c,l,o,_,_,(rides.matching mF).union mN fun z hz hz' => ?_,
    Thick.append S' hN order,routes_union RF RN fun q hq t ht => ?_⟩
  · exact lt_irrefl _ (order z z hz hz')
  exact ((cov q hq).avoid (aside.cell t ht) (aside.arms t ht)).symm

/-- Under the assumptions of `Parted`, sets of the two children stay
disjoint after they are pushed out. -/
theorem Parted.apart_covered {a : Active E T Z M n d} {p : Press (internal E T) G T K W}
    {a₁ : Active E₁ T₁ Z₁ M₁ n₁ d₁} {a₂ : Active E₂ T₂ Z₂ M₂ n₂ d₂}
    {f₁ : Fin n₁ → Fin n} {f₂ : Fin n₂ → Fin n} {s₁ s₂ : ℕ} {D : Column.Rotation a.P}
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    {v : Fin n} {x y : Fin ℓ → Fin n} {B : Chord n → Set V}
    (h : Parted a p a₁ a₂ f₁ f₂ s₁ s₂ e l v x y B) (pos : 0 < ℓ) (ed : e ≤ d)
    {A C : Set V} (hA : Covered a p E₁ T₁ f₁ s₁ e A) (hC : Covered a p E₂ T₂ f₂ s₂ e C) :
    Disjoint A C := by
  have w₁ := h.first
  have w₂ := h.second
  have room := w₁.room
  refine hC.avoid (fun Y hY => (hA.avoid (fun X hX => ?_) fun i => ?_).symm)
    fun j => (hA.avoid (fun X hX => ?_) fun i => ?_).symm
  · exact (p.apart _ (hX.trans w₁.sub) _ (hY.trans w₂.sub) (h.apart.mono hX hY)).symm
  · exact p.miss (hY.trans w₂.sub) (w₁.columns i) ((h.tail₁ i).mono_right hY).symm
  · exact (p.miss (hX.trans w₁.sub) (w₂.columns j) ((h.tail₂ j).mono_right hX).symm).symm
  refine private_apart a.U (by omega) ed fun eq => ?_
  have := (h.lead i ⟨0,pos⟩).trans (h.mid j ⟨0,pos⟩)
  exact lt_irrefl _ (eq ▸ this)

/-- A cross in the first child raises the number of nested crosses of
the second. -/
theorem Parted.nested_second {a : Active E T Z M n d} {p : Press (internal E T) G T K W}
    {a₁ : Active E₁ T₁ Z₁ M₁ n₁ d₁} {a₂ : Active E₂ T₂ Z₂ M₂ n₂ d₂}
    {f₁ : Fin n₁ → Fin n} {f₂ : Fin n₂ → Fin n} {s₁ s₂ : ℕ} {D : Column.Rotation a.P}
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    {v : Fin n} {x y : Fin ℓ → Fin n} {B : Chord n → Set V}
    (h : Parted a p a₁ a₂ f₁ f₂ s₁ s₂ e l v x y B) (hℓ : 0 < ℓ)
    (pos₁ : 0 < n₁) (pos : 0 < n₂) (few : 4*u ≤ m) (wide : 2*m ≤ n₂)
    (deep : rotateDepth m < s) (es : e+s ≤ d) (c : a.Cuts D) (o : Oriented a.U e l)
    (cross : ¬ a₁.Free s (Nested · 1)) (no : a.Free s (Nested · (u+1))) :
    a₂.Free s (Nested · u) := by
  intro b hb bs bad
  have room := h.first.room
  unfold Active.Free at cross
  push Not at cross
  obtain ⟨b₁,hb₁,bs₁,one⟩ := cross
  obtain ⟨F₁,C₁,m₁,x₁,R₁,cov₁⟩ := h.first.push p o (by omega) hb₁ (by omega) one
  obtain ⟨F₂,C₂,m₂,⟨A,nest⟩,R₂,cov₂⟩ := h.second.push p o (by omega) (by omega) (by omega)
    (bad.nested pos few wide hb le_rfl (by omega))
  have rides₁ := Rides.of_strictMono h.mono₁ F₁ pos₁
  have rides := Rides.of_strictMono h.mono₂ F₂ pos
  have order : ∀ x y, Marked (relabel f₁ F₁) x → Marked (relabel f₂ F₂) y →
      clock v x < clock v y := by
    intro x' y' hx hy
    obtain ⟨i,rfl⟩ := marked_range hx
    obtain ⟨j,rfl⟩ := marked_range hy
    exact (h.lead i ⟨0,hℓ⟩).trans (h.mid j ⟨0,hℓ⟩)
  refine no e (by omega) es ⟨D,c,l,o,_,_,
    (rides₁.matching m₁).union (rides.matching m₂) fun z hz hz' => ?_,
    (rides₁.nested x₁).join (A.relabel rides) (rides.nested_at A nest) order,
    routes_union R₁ R₂ fun q hq t ht => ?_⟩
  · exact lt_irrefl _ (order z z hz hz')
  exact h.apart_covered hℓ (by omega) (cov₁ q hq) (cov₂ t ht)

#print axioms marked_range
#print axioms Recorded.descend
#print axioms Parted.apart_covered
#print axioms Parted.nested_second
end GNRS.Tiles
