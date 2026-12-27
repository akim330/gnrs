module

public import Proofs.Combinatorics.GNRSAugmentAssemble
public import Proofs.Combinatorics.GNRSAugmentBasic
public import Proofs.Combinatorics.GNRSEarRoutes

/-!
# Joining rerouted reserves to a retained transaction

The retained chords use their original reserves. For new chords we
convert vertex endpoints back into rim indices using injectivity of
the rim listing. Both families stay disjoint from the spare path.
-/

@[expose] public section

namespace GNRS.Augment
open SimpleGraph Set

variable {n : ℕ} {V I : Type*} {G : SimpleGraph V} {S W : Set V} {f : Fin n → V}
  {P : Bend.Family n} {U : Bend.Chord n → Set V} {Q : I → Set V} {u v : I → Fin n}

/-- The prescribed intersection with the whole rim gives an exact
pair of indices because the rim listing has no repetitions. -/
lemma Pairs.route (new : Pairs G (range f) Q (f ∘ u) (f ∘ v)) (inj : Function.Injective f)
    (sub : ∀ i, Q i ⊆ S) (i : I) : Ear.Route G S f {u i,v i} (Q i) := by
  refine ⟨sub i,new.conn i,?_⟩
  intro x
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hx
    exact (new.terminal hx ⟨x,rfl⟩).imp (fun h => inj h) (fun h => inj h)
  · rintro (rfl | rfl)
    · exact new.major_mem i
    · exact new.minor_mem i

/-- Install the new reserve for each new chord and use the previous
choice everywhere else. In particular the old assignment is unchanged
on every retained chord, including if there are no new chords. -/
theorem join [Fintype I] (inj : Function.Injective f) (old : Ear.Routes G S f P U)
    (new : Pairs G (range f) Q (f ∘ u) (f ∘ v)) (sub : ∀ i, Q i ⊆ S)
    (mixed : ∀ p ∈ P, ∀ i, Disjoint (U p) (Q i))
    (sep : Pairwise fun i j => Disjoint ({u i,v i} : Bend.Chord n) {u j,v j})
    (apart : Disjoint P (chords u v))
    (wo : ∀ p ∈ P, Disjoint (U p) W) (wn : ∀ i, Disjoint (Q i) W) :
    ∃ U', Ear.Routes G S f (P ∪ chords u v) U' ∧ (∀ p ∈ P, U' p = U p) ∧
      ∀ p ∈ P ∪ chords u v, Disjoint (U' p) W := by
  let c (i : I) : Bend.Chord n := {u i,v i}
  let U' := Function.extend c Q U
  have save (p : Bend.Chord n) (hp : p ∈ P) : U' p = U p := by
    apply Function.extend_apply'
    rintro ⟨i,rfl⟩
    exact Finset.disjoint_left.mp apart hp (mem_chords.mpr ⟨i,rfl⟩)
  have put (i : I) : U' {u i,v i} = Q i := (chords_inj sep).extend_apply Q U i
  refine ⟨U',⟨?_,?_⟩,save,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rw [save p hp]
      exact old.route p hp
    obtain ⟨i,rfl⟩ := mem_chords.mp hp
    rw [put]
    exact new.route inj sub i
  · intro p hp q hq ne
    rcases Finset.mem_union.mp hp with hp | hp <;>
      rcases Finset.mem_union.mp hq with hq | hq
    · rw [save p hp,save q hq]
      exact old.disjoint p hp q hq ne
    · obtain ⟨j,rfl⟩ := mem_chords.mp hq
      rw [save p hp,put]
      exact mixed p hp j
    · obtain ⟨i,rfl⟩ := mem_chords.mp hp
      rw [put,save q hq]
      exact (mixed q hq i).symm
    · obtain ⟨i,rfl⟩ := mem_chords.mp hp
      obtain ⟨j,rfl⟩ := mem_chords.mp hq
      rw [put,put]
      exact new.disjoint (fun eq => ne (congrArg c eq))
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rw [save p hp]
      exact wo p hp
    obtain ⟨i,rfl⟩ := mem_chords.mp hp
    rw [put]
    exact wn i

end GNRS.Augment
