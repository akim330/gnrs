import Proofs.Combinatorics.GNRSChannelAnnulusArm
import Proofs.Combinatorics.GNRSChannelAnnulusTrace

/-!
# Extending selected chords through one or two bands

Neither the two initial levels nor the two final levels need to
agree when two separate channels supply the banks. For a single
channel, disjointness of the reserves ensures disjointness of
the selected columns on different bars.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List

variable {V : Type*} {G : SimpleGraph V} {w n d a c n' d' a' c' : ℕ} {S E R E' R' : Set V}
  {u v x : Fin w → V} {W : Fin w → Set V} {A : Fin w → List V}
  {U : Channel G n d} {T : Channel G n' d'} {f q : Fin w → Fin n} {g : Fin w → Fin n'}

theorem Across.left_inj (h : Across G S E u v W) : Function.Injective u := by
  intro i j e
  by_contra ne
  exact Set.disjoint_left.mp (h.apart i j ne) (h.first i) (e.symm ▸ h.first j)

theorem Across.right_inj (h : Across G S E u v W) : Function.Injective v := by
  intro i j e
  by_contra ne
  exact Set.disjoint_left.mp (h.apart i j ne) (h.last i) (e.symm ▸ h.last j)

theorem Lanes.enlarge (h : Lanes G E R u x A) (sub : E ⊆ E')
    (back : E ∩ R' ⊆ R) : Lanes G E' R' u x A :=
  ⟨h.line,fun i => (h.sub i).trans sub,
    fun i z m t => h.pin i z m (back ⟨h.sub i m,t⟩),h.apart⟩

theorem leg_lanes (U : Channel G n d) (ha : 1 ≤ a) (ac : a ≤ c) (cd : c ≤ d)
    (inj : Function.Injective (U.stop (a-1) ∘ f)) :
    Lanes G (U.band a (c-a)) (nodes (U.wheel c).rim)
      (U.stop (a-1) ∘ f) (U.stop (c-1) ∘ f) (U.leg a c ∘ f) := by
  refine ⟨fun i => U.leg_line ha ac cd (f i),fun i => U.leg_band ha ac cd (f i),
    fun i => U.leg_pin ha cd (f i),fun i j ne => ?_⟩
  have diff : f i ≠ f j := fun e => ne (inj (congrArg (U.stop (a-1)) e))
  exact (U.private_dis (by omega) cd diff).mono (U.leg_sub ha cd _) (U.leg_sub ha cd _)

/-- Both banks on the same wheel. The two roots on each chord
are distinct, and roots on different chords are automatically distinct. -/
theorem Across.one (h : Across G S (U.band a (c-a))
    (U.stop (a-1) ∘ f) (U.stop (a-1) ∘ q) W)
    (ha : 1 ≤ a) (ac : a ≤ c) (cd : c ≤ d)
    (sub : U.band a (c-a) ⊆ S) (diff : ∀ i, f i ≠ q i) :
    ∃ P, Bars G S (nodes (U.wheel c).rim) (U.stop (c-1) ∘ f) (U.stop (c-1) ∘ q) P ∧
      ∀ i, Trace G (U.band a (c-a)) (W i) (U.stop (a-1) (f i)) (U.stop (a-1) (q i))
        (U.leg a c (f i)) (U.leg a c (q i)) (P i) := by
  refine h.extend (U.leg_lanes ha ac cd h.left_inj) (U.leg_lanes ha ac cd h.right_inj)
    (fun i j => ?_) sub (fun _ m => .inl ⟨c,ac,by omega,m⟩)
  have ne : f i ≠ q j := by
    intro e
    by_cases eq : i = j
    · subst j
      exact diff i e
    have s : U.stop (a-1) (f i) ∈ W j := by rw [e]; exact h.last j
    exact Set.disjoint_left.mp (h.apart i j eq) (h.first i) s
  exact (U.private_dis (by omega) cd ne).mono (U.leg_sub ha cd _) (U.leg_sub ha cd _)

/-- Two distinct channels. A bar is still recorded in the original
orientation from the first active wheel to the second. -/
theorem Across.two (h : Across G S (U.band a (c-a) ∪ T.band a' (c'-a'))
    (U.stop (a-1) ∘ f) (T.stop (a'-1) ∘ g) W)
    (ha : 1 ≤ a) (ac : a ≤ c) (cd : c ≤ d)
    (ha' : 1 ≤ a') (ac' : a' ≤ c') (cd' : c' ≤ d')
    (sub : U.band a (c-a) ∪ T.band a' (c'-a') ⊆ S)
    (dis : Disjoint (U.band a (c-a)) (T.band a' (c'-a'))) :
    ∃ P, Bars G S (nodes (U.wheel c).rim ∪ nodes (T.wheel c').rim)
      (U.stop (c-1) ∘ f) (T.stop (c'-1) ∘ g) P ∧
      ∀ i, Trace G (U.band a (c-a) ∪ T.band a' (c'-a')) (W i)
        (U.stop (a-1) (f i)) (T.stop (a'-1) (g i))
        (U.leg a c (f i)) (T.leg a' c' (g i)) (P i) := by
  have l : nodes (U.wheel c).rim ⊆ U.band a (c-a) := fun _ m => .inl ⟨c,ac,by omega,m⟩
  have r : nodes (T.wheel c').rim ⊆ T.band a' (c'-a') := fun _ m => .inl ⟨c',ac',by omega,m⟩
  have p := U.leg_lanes ha ac cd h.left_inj
  have q' := T.leg_lanes ha' ac' cd' h.right_inj
  exact h.extend (p.enlarge subset_union_left (fun _ m =>
    m.2.resolve_right fun z => Set.disjoint_left.mp dis m.1 (r z)))
    (q'.enlarge subset_union_right (fun _ m =>
    m.2.resolve_left fun z => Set.disjoint_left.mp dis (l z) m.1))
    (fun i j => dis.mono (p.sub i) (q'.sub j)) sub (union_subset_union l r)

#print axioms leg_lanes
#print axioms Across.one
#print axioms Across.two

end GNRS.Flat.Channel
