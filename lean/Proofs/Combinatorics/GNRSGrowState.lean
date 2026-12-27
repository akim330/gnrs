import Proofs.Combinatorics.GNRSSurgeryState
import Proofs.Combinatorics.GNRSGrowPlace
import Proofs.Combinatorics.GNRSGrowJoin
import Proofs.Combinatorics.GNRSGrowJump

/-!
# The three patterns of the surgery induction

The preceding results restated for `Thick`, `Nested` and `Leaping`, the
patterns bounded in an active cell. Each has a subfamily of bounded
size and is preserved by relabelling. The patterns with parameter zero
occur in the empty family.

A nonempty crooked matching always contains a cross. Otherwise take a
chord. Both of its sides contain marked sites, and a chord on one side
has a smaller side with the same property. This cannot go on forever.
-/

noncomputable section
open scoped Classical
namespace GNRS.Bend
open Tiles

variable {n n' k l q g κ : ℕ} {M F F₁ N : Family n} {τ : Fin n → Fin n'}
  {u : Fin n} {v : Fin n'}

section Cross

/-- A chord which is crossed gives one cross. -/
theorem Nested.of_crossed {p : Chord n} (hp : p ∈ M) (hm : Matching M)
    (cross : ¬ Uncrossed M p) : Nested M 1 := by
  unfold Uncrossed at cross
  push Not at cross
  obtain ⟨a,ha,b,hb,q,hq,x,hx,y,hy,axb,bya⟩ := cross
  have h₁ := clock_lt_of_between axb
  have h₂ := clock_lt_of_between (axb.cross bya).2.rotate
  have xy : x ≠ y := fun e => axb.exclude (e ▸ bya)
  have ax : clock a a < clock a x :=
    (clock_min a x).lt_of_ne ((clock_injective a).ne axb.distinct.1)
  have ab := hm.pair hp ha hb axb.distinct.2.2 ▸ hp
  have xy := hm.pair hq hx hy xy ▸ hq
  refine ⟨a,⟨fun _ => a,fun _ => x,fun _ => b,fun _ => y,fun _ => ab,fun _ => xy,
    fun _ => ax,fun _ => ?_,fun i j ij => ?_,fun _ _ => h₁⟩,fun i j ij => ?_⟩
  · have := (between_clock a).mp bya
    have := clock_min a y
    have := clock_min a b
    omega
  · exact (ij.ne (Subsingleton.elim i j)).elim
  exact (ij.ne (Subsingleton.elim i j)).elim

/-- A nonempty crooked matching contains a cross. -/
theorem Crooked.nested_one (h : Crooked M) (ne : M.Nonempty) : Nested M 1 := by
  obtain ⟨p,hp⟩ := ne
  by_contra no
  have flat : ∀ q ∈ M, Uncrossed M q := fun q hq => by
    by_contra cross
    exact no (Nested.of_crossed hq h.toMatching cross)
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp (h.two p hp)
  obtain ⟨_,_,bad,_⟩ := h.hot_inside (Hot := fun _ => False) (fun q hq _ => flat q hq) hp id
    (show a ∈ p by simp [e]) (show b ∈ p by simp [e]) ab
  exact bad

end Cross

section Trivial

theorem leaping_zero (pos : 0 < n) (l : ℕ) : Leaping l 0 (∅ : Family n) := by
  refine ⟨∅,∅,subset_rfl,subset_rfl,⟨⟨by simp,by simp⟩,by simp,
    ⟨⟨0,pos⟩,⟨0,pos⟩,by simp [Banks]⟩,by simp [Planar],rfl,by simp,
    fun _ => ⟨0,pos⟩,by simp,by simp⟩⟩

theorem thick_zero (pos : 0 < n) (κ : ℕ) : Thick κ 0 (∅ : Family n) :=
  ⟨⟨0,pos⟩,⟨⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩⟩

theorem nested_zero (pos : 0 < n) : Nested (∅ : Family n) 0 :=
  ⟨⟨0,pos⟩,⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
    fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
    fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩

end Trivial

section Named

theorem Leaping.mono (h : Leaping l k F) (sub : F ⊆ M) : Leaping l k M := by
  obtain ⟨A,B,hA,hB,lp⟩ := h
  exact ⟨A,B,hA.trans sub,hB.trans sub,lp⟩

theorem Thick.mono (h : Thick κ g F) (sub : F ⊆ M) : Thick κ g M := by
  obtain ⟨z,⟨S⟩⟩ := h
  exact ⟨z,⟨⟨S.part,fun i => (S.sub i).trans sub,S.thick,S.before⟩⟩⟩

/-- A leap with k jumps needs 2kl base chords and its k jumps. -/
theorem Leaping.small (h : Leaping l k F) :
    ∃ F' ⊆ F, Leaping l k F' ∧ F'.card ≤ 2*k*l + k := by
  obtain ⟨A,B,hA,hB,lp⟩ := h
  obtain ⟨A',sub,lp',size⟩ := lp.small
  refine ⟨A' ∪ B,Finset.union_subset (sub.trans hA) hB,
    ⟨A',B,Finset.subset_union_left,Finset.subset_union_right,lp'⟩,?_⟩
  have := Finset.card_union_le A' B
  have := lp.card
  omega

theorem Thick.small (h : Thick κ g F) : ∃ F' ⊆ F, Thick κ g F' ∧ F'.card ≤ 2*κ*g := by
  obtain ⟨z,⟨S⟩⟩ := h
  obtain ⟨F',sub,hS,size⟩ := S.small
  exact ⟨F',sub,⟨z,hS⟩,size⟩

theorem Leaping.relabel (h : Leaping l k F) (r : Rides F τ u v) :
    Leaping l k (relabel τ F) := by
  obtain ⟨A,B,hA,hB,lp⟩ := h
  exact ⟨_,_,Finset.image_subset_image hA,Finset.image_subset_image hB,
    (r.mono (Finset.union_subset hA hB)).leap lp⟩

theorem Thick.relabel (h : Thick κ g F) (r : Rides F τ u v) : Thick κ g (relabel τ F) :=
  r.successive h

/-- Record one more pattern after g patterns read from the cut z. -/
theorem Thick.append {z : Fin n} (S : Successive F₁ z g κ) (hN : Crosscap N κ ∨ Handle N κ)
    (after : ∀ x y, Marked F₁ x → Marked N y → clock z x < clock z y) :
    Thick κ (g+1) (F₁ ∪ N) := ⟨z,S.append hN after⟩

end Named

#print axioms Nested.of_crossed
#print axioms Crooked.nested_one
#print axioms leaping_zero
#print axioms thick_zero
#print axioms nested_zero
#print axioms Leaping.mono
#print axioms Thick.mono
#print axioms Leaping.small
#print axioms Thick.small
#print axioms Leaping.relabel
#print axioms Thick.relabel
#print axioms Thick.append

end GNRS.Bend
