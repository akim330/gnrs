import Proofs.Combinatorics.GNRSPartingMerge
import Proofs.Combinatorics.GNRSCylinderAvailable

/-!
# Keeping selected columns of a channel

All rows are kept. The radial paths of the selected columns are kept
literally, and the wheels are the same circuits with merged blocks.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat.Channel
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {n m d r : ℕ} {o : Fin n} {f : Fin m → Fin n}

/-- The channel on the columns f. The partition Q of the wheel is
chosen once and used on all rows. -/
def choose (U : Channel G n d) (Q : Parts o m 0 n) (hm : 4 ≤ m)
    (pick : ∀ i : Fin m, spin o (Q.pick i) = f i) (inj : Function.Injective f) :
    Channel G m d where
  wheel r := (U.wheel r).merge Q hm
  start r j := U.start r (f j)
  stop r j := U.stop r (f j)
  mid r j := U.mid r (f j)
  apart r hr s hs ne := by
    rw [Wheel.merge_nodes,Wheel.merge_nodes]
    exact U.apart r hr s hs ne
  first r hr j := (U.wheel r).merge_block Q hm pick j (U.first r hr (f j))
  last r hr j := (U.wheel (r+1)).merge_block Q hm pick j (U.last r hr (f j))
  path r hr j := U.path r hr (f j)
  clear r hr j s hs := by
    rw [Wheel.merge_nodes]
    exact U.clear r hr (f j) s hs
  disjoint r hr s hs i j ne := U.disjoint r hr s hs (f i) (f j) (ne.imp_right inj.ne)

theorem choose_nodes (U : Channel G n d) (Q : Parts o m 0 n) (hm : 4 ≤ m)
    (pick : ∀ i : Fin m, spin o (Q.pick i) = f i) (inj : Function.Injective f) (r : ℕ) :
    nodes ((U.choose Q hm pick inj).wheel r).rim = nodes (U.wheel r).rim :=
  (U.wheel r).merge_nodes Q hm

theorem choose_block (U : Channel G n d) (Q : Parts o m 0 n) (hm : 4 ≤ m)
    (pick : ∀ i : Fin m, spin o (Q.pick i) = f i) (inj : Function.Injective f) (r : ℕ)
    (j : Fin m) :
    nodes ((U.wheel r).block (f j)) ⊆ nodes (((U.choose Q hm pick inj).wheel r).block j) :=
  (U.wheel r).merge_block Q hm pick j

/-- A choice of q rows from row r on and of columns f in cyclic order,
in any graph H containing the edges used. -/
theorem Available.selected {H : SimpleGraph V} {U : Channel G n d} {q : ℕ}
    (v : U.Available H r q) (hm : 4 ≤ m)
    (cyc : ∃ v, StrictMono (Bend.clock v ∘ f)) :
    ∃ C : Channel H m q, (∀ i j, C.start i j = U.start (r+i) (f j)) ∧
      (∀ i j, C.stop i j = U.stop (r+i) (f j)) ∧ (∀ i j, C.mid i j = U.mid (r+i) (f j)) ∧
      (∀ i ≤ q, nodes (C.wheel i).rim = nodes (U.wheel (r+i)).rim) ∧
      ∀ i ≤ q, ∀ j, nodes ((U.wheel (r+i)).block (f j)) ⊆ nodes ((C.wheel i).block j) := by
  obtain ⟨o,inc⟩ := cyc
  obtain ⟨Q,pick⟩ := Parts.around (show 0 < m by omega) f inc
  have inj : Function.Injective f :=
    fun _ _ e => inc.injective (congrArg (Bend.clock o) e)
  refine ⟨v.channel.choose Q hm pick inj,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro i hi
    rw [choose_nodes,v.channel_rim hi]
  intro i hi j
  rw [← v.channel_block hi]
  exact v.channel.choose_block Q hm pick inj i j

#print axioms choose
#print axioms choose_nodes
#print axioms choose_block
#print axioms Available.selected
end GNRS.Flat.Channel
