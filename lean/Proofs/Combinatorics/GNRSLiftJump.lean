import Proofs.Combinatorics.GNRSLiftBridge
import Proofs.Combinatorics.GNRSLiftOne

/-!
# One more jump through the deleted region

The second child of a split has a leap with k jumps. Rotate it until its
base is in nested order from the first column, and push it out inside
the flank Q₂. Augmentation there and a path on the other flank give a
new chord, whose far end lies among the columns of the first child. The
parallel chords of the split separate it from all old sites, so the
parent has a leap with k+1 jumps.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Rotate

universe u
variable {V : Type u} [Fintype V] {E E' E₁ E₂ G : SimpleGraph V} {M M' M₁ M₂ : List V}
  {T T' T₁ T₂ Z Z' Z₁ Z₂ K W : Set V} {n d n' d' n₁ d₁ n₂ d₂ s e m h k t t' ℓ : ℕ}

/-- A leap also has every smaller separation. -/
theorem leap_weaken {P Q : Family n} (lp : Leap P Q k t) (le : t' ≤ t) : Leap P Q k t' := by
  obtain ⟨f,mem,far⟩ := lp.major
  exact ⟨lp.matching,lp.disjoint,lp.transaction,lp.planar,lp.card,
    fun q hq x hx y hy ne => le.trans (lp.long q hq x hx y hy ne),
    f,mem,fun q hq r hr ne => le.trans (far q hq r hr ne)⟩

/-- The routes pushed out of a child stay in its flank. -/
theorem Flank.covered {a : Active E T Z M n d} {p : Press (internal E T) G T K W}
    {a' : Active E' T' Z' M' n' d'} {f : Fin n' → Fin n} {r : ℕ} {D : Column.Rotation a.P}
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim} {Q X C : Set V}
    (q : Flank a p a' f r e l Q X m) (c : Covered a p E' T' f r e C) : C ⊆ Q := by
  obtain ⟨A,sub,conn,⟨j,z,hz,hc⟩,cov⟩ := c
  exact cov.trans (Set.union_subset (q.closed A sub conn ⟨z,hz,q.columns j hc⟩)
    (Set.iUnion_subset q.columns))

variable {a : Active E T Z M n d} {p : Press (internal E T) G T K W}
  {a₁ : Active E₁ T₁ Z₁ M₁ n₁ d₁} {a₂ : Active E₂ T₂ Z₂ M₂ n₂ d₂}
  {f₁ : Fin n₁ → Fin n} {f₂ : Fin n₂ → Fin n} {s₁ s₂ : ℕ} {D : Column.Rotation a.P}
  {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {v : Fin n} {x y : Fin ℓ → Fin n} {B : Chord n → Set V}

theorem Parted.leap_second (q : Parted a p a₁ a₂ f₁ f₂ s₁ s₂ e l v x y B)
    (cr : Crossover a p a₁ a₂ f₁ f₂ s₁ s₂ e l (rungs x y) B h)
    (ht : 1 ≤ t') (tℓ : t' ≤ ℓ) (tt : 2*(k+1)*t' ≤ t) (big : 2*(k+1) ≤ h+1)
    (pos : 0 < n₂) (few : 4*k*t+2*k ≤ m) (wide : 2*m ≤ n₂)
    (deep : rotateDepth m < s) (es : e+s ≤ d) (c : a.Cuts D) (o : Oriented a.U e l)
    (no : a.Free s (Leaping t' (k+1))) : a₂.Free s (Leaping t k) := by
  intro b₀ hb bs bad
  have room := q.first.room
  obtain ⟨N,C,_,⟨P,J,rfl,line,lp⟩,R,cov⟩ := q.second.push p o (by omega) (by omega) (by omega)
    (bad.leap pos few wide hb le_rfl (by omega))
  obtain ⟨Q₁,W₁,Q₂,W₂,F₁,F₂,dis,off,join⟩ := cr
  -- The pushed leap is in nested order from v and lies in the flank.
  have rides := Rides.of_strictMono q.mono₂ (P ∪ J) pos
  have line' := line.relabel (rides.mono Finset.subset_union_left)
  have lp' := leap_weaken (rides.leap lp) tt
  have R' : Ear.Routes (internal E T) Q₂ (a.U.stop (e-1)) (relabel f₂ P ∪ relabel f₂ J) C := by
    rw [Bend.relabel,Bend.relabel,← Finset.image_union]
    exact ⟨fun r hr => ⟨F₂.covered (cov r hr),(R.route r hr).conn,(R.route r hr).ends⟩,
      R.disjoint⟩
  have wider {n₀ : ℕ} (f : Fin n₀ → Fin n) (Q : Set V) :
      (Subtype.val ⁻¹' Set.range (a.U.stop (e-1) ∘ f) : Set Q) ⊆
        Subtype.val ⁻¹' Set.range (a.U.stop (e-1)) :=
    Set.preimage_mono (Set.range_comp_subset_range _ _)
  obtain ⟨P',sub,J',α,β,U,lq,inQ,hα,hβ,free,RU⟩ := bridge (a.U.inj (by omega) (by omega))
    ht lp' R' (linkage_less F₂.link (by omega) (wider f₂ Q₂))
    (linkage_less F₁.link (by omega) (wider f₁ Q₁)) F₁.sub F₂.sub dis q.routes off join
  -- Gates in the flanks are columns of the respective children.
  have second : ∀ z, a.U.stop (e-1) z ∈ Q₂ → ∀ j,
      clock v (x j) < clock v z ∧ clock v z < clock v (y j) := by
    intro z hz j
    obtain ⟨i,rfl⟩ := F₂.gates z hz
    exact ⟨q.mid i j,q.back i j⟩
  have first : ∀ j, clock v β < clock v (x j) := by
    obtain ⟨i,rfl⟩ := F₁.gates β hβ
    exact q.lead i
  have zero : Fin ℓ := ⟨0,by omega⟩
  have apart : ∀ z, a.U.stop (e-1) z ∈ Q₂ → z ≠ β := fun z hz eq =>
    lt_asymm (second z hz zero).1 (eq ▸ first zero)
  obtain ⟨new,_⟩ := Leap.grow (k := k+1) lq (by omega) (line'.mono sub) tℓ q.inc q.dec
    (fun z hz => second z (inQ z hz)) (second α hα) first free
    (fun hz => apart β (inQ β hz) rfl) (apart α hα)
  have all : insert {α,β} (P' ∪ J' ∪ rungs x y) = P' ∪ rungs x y ∪ insert {α,β} J' := by
    ext r
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto
  refine no e (by omega) es ⟨D,c,l,o,_,U,new.matching,
    ⟨_,_,Finset.subset_union_left,Finset.subset_union_right,new⟩,?_⟩
  rw [← all]
  exact RU

#print axioms leap_weaken
#print axioms Flank.covered
#print axioms Parted.leap_second
end GNRS.Tiles
