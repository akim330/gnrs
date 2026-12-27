import Proofs.Combinatorics.GNRSLiftOne

/-!
# The two children of a split play the same role

From the cut v the order is first child, x, second child, y reversed.
Cut just before the second child instead. The order becomes second
child, y reversed, first child, x. This is the same picture with the
children exchanged and with y and x listed backwards.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {E E₁ E₂ G : SimpleGraph V} {M M₁ M₂ : List V}
  {T T₁ T₂ Z Z₁ Z₂ K W : Set V} {n d n₁ d₁ n₂ d₂ e h ℓ : ℕ}

/-- Exchanging the ends and the order of the chords gives the same family. -/
theorem rungs_swap (x y : Fin ℓ → Fin n) : rungs (y ∘ Fin.rev) (x ∘ Fin.rev) = rungs x y := by
  ext q
  simp only [rungs,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.rev,Finset.pair_comm _ _⟩
  rintro ⟨i,rfl⟩
  exact ⟨i.rev,by rw [Fin.rev_rev]; exact Finset.pair_comm _ _⟩

variable {a : Active E T Z M n d} {p : Press (internal E T) G T K W}
  {a₁ : Active E₁ T₁ Z₁ M₁ n₁ d₁} {a₂ : Active E₂ T₂ Z₂ M₂ n₂ d₂}
  {f₁ : Fin n₁ → Fin n} {f₂ : Fin n₂ → Fin n} {s₁ s₂ : ℕ} {D : Column.Rotation a.P}
  {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {v : Fin n} {x y : Fin ℓ → Fin n} {B : Chord n → Set V}

theorem Parted.swap (q : Parted a p a₁ a₂ f₁ f₂ s₁ s₂ e l v x y B) (hℓ : 0 < ℓ)
    (pos : 0 < n₂) :
    Parted a p a₂ a₁ f₂ f₁ s₂ s₁ e l (f₂ ⟨0,pos⟩) (y ∘ Fin.rev) (x ∘ Fin.rev) B := by
  have low (j) : clock v (f₂ ⟨0,pos⟩) ≤ clock v (f₂ j) :=
    q.mono₂.monotone (Fin.le_def.mpr (Nat.zero_le _))
  have xe (j) := q.mid ⟨0,pos⟩ j
  have ye (j) := q.back ⟨0,pos⟩ j
  have fe (i) : clock v (f₁ i) < clock v (f₂ ⟨0,pos⟩) := (q.lead i ⟨0,hℓ⟩).trans (xe _)
  have eq := rungs_swap x y
  exact
    { first := q.second
      second := q.first
      apart := q.apart.symm
      tail₁ := q.tail₂
      tail₂ := q.tail₁
      mono₁ := fun i j ij => (clock_cut v _ _ _).mpr (.inl ⟨low i,.inl (q.mono₂ ij)⟩)
      mono₂ := fun i j ij => (clock_cut v _ _ _).mpr (.inr ⟨q.mono₁ ij,fe j⟩)
      inc := fun i j ij => (clock_cut v _ _ _).mpr
        (.inl ⟨(ye _).le,.inl (q.dec (Fin.rev_lt_rev.mpr ij))⟩)
      dec := fun i j ij => (clock_cut v _ _ _).mpr
        (.inr ⟨q.inc (Fin.rev_lt_rev.mpr ij),xe _⟩)
      lead := fun i j => (clock_cut v _ _ _).mpr (.inl ⟨low i,.inl (q.back i _)⟩)
      mid := fun i j => (clock_cut v _ _ _).mpr (.inl ⟨(ye _).le,.inr (fe i)⟩)
      back := fun i j => (clock_cut v _ _ _).mpr (.inr ⟨q.lead i _,xe _⟩)
      routes := by
        change Ear.Routes _ _ _ (rungs (y ∘ Fin.rev) (x ∘ Fin.rev)) B
        rw [eq]
        exact q.routes
      aside₁ := by
        change Aside a p T₂ f₂ s₂ e (rungs (y ∘ Fin.rev) (x ∘ Fin.rev)) B
        rw [eq]
        exact q.aside₂
      aside₂ := by
        change Aside a p T₁ f₁ s₁ e (rungs (y ∘ Fin.rev) (x ∘ Fin.rev)) B
        rw [eq]
        exact q.aside₁ }

theorem Crossover.swap (c : Crossover a p a₁ a₂ f₁ f₂ s₁ s₂ e l (rungs x y) B h) :
    Crossover a p a₂ a₁ f₂ f₁ s₂ s₁ e l (rungs (y ∘ Fin.rev) (x ∘ Fin.rev)) B h := by
  rw [rungs_swap]
  obtain ⟨Q₁,W₁,Q₂,W₂,F₁,F₂,dis,off,join⟩ := c
  refine ⟨Q₂,W₂,Q₁,W₁,F₂,F₁,dis.symm,fun q hq => Set.union_comm Q₁ Q₂ ▸ off q hq,?_⟩
  intro w₂ h₂ w₁ h₁
  obtain ⟨X,s,conn,x₁,x₂,o₁,o₂,rest⟩ := join w₁ h₁ w₂ h₂
  exact ⟨X,s,conn,x₂,x₁,o₂,o₁,rest⟩

#print axioms rungs_swap
#print axioms Parted.swap
#print axioms Crossover.swap
end GNRS.Tiles
