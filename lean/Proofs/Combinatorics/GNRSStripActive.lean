import Proofs.Combinatorics.GNRSStripHost

/-!
# Reusing the active collars after the second cut

All the survey data are local to the collar in question, so they
apply unchanged to any restriction keeping that part of the active
society and all the indicated edges of the shifted channel.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
    {Z K R J S D X Y : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y : V}


namespace ThreeCuts

variable {q q' : ℕ} {f : Fin k → Fin n} {g : Fin k → Fin n'}
    (b : ThreeCuts G Z K R D₀ U a c q)
    (b' : ThreeCuts G Z J S D₁ T a' c' q')


variable (e : U.Available H a (c+q))

include b in
lemma held (r s : ℕ) (fit : r+s ≤ c+q) : e.channel.band r s ⊆ K := by
  rw [e.channel_band fit]
  exact b.nest.band_subset (by have := b.pos; omega) (by have := b.depth; omega)

theorem ready (small : X ⊆ b.active.society) (all : b.active.society ∩ K ⊆ X) :
    e.channel.Ready X c q := by
  have h := e.ready (b.mid.ready b.nest (by have := b.pos; omega)
    (by have := b.depth; omega : a+c+q ≤ d)) (by have := b.space; omega) le_rfl
  refine ⟨h.pos,h.room,?_,fun _ m => h.outside ⟨m.1,small m.2⟩⟩
  intro x m
  exact all ⟨h.inside m,b.held e c q le_rfl (.inl ⟨c,le_rfl,by omega,m⟩)⟩

theorem survey (le : H ≤ b.host)
    (small : X ⊆ b.active.society) (all : b.active.society ∩ K ⊆ X) :
    ∃ s : Survey e.channel X K 1 c, s.openSide = fun t => Nest.gap G Z K R D₀ U (a+t) := by
  have room : c ≤ c+q := by omega
  have space := b.space
  have depth := b.depth
  have good : e.channel.band 1 (c-1) ⊆ b.active.society := by
    rw [e.channel_band (by omega)]
    exact b.mid.band_society (by omega) (by omega)
  exact b.nest.survey_exact le_rfl space room (by omega : a+c ≤ d)
    (fun _ h => e.channel_rim (h.trans room)) (fun _ _ => rfl)
    ((Set.subset_inter good (b.held e 1 (c-1) (by omega))).trans all)
    (fun _ _ m n adj => b.active.local_edge b.test (le adj) (small m) (small n))

theorem joint_space (dis : Disjoint K J) :
    b.active.society ∩ K ⊆ b.active.society ∩ b'.active.society ∧
    b'.active.society ∩ J ⊆ b.active.society ∩ b'.active.society :=
  ⟨fun _ h => ⟨h.1,b'.active.other dis h.2⟩,
    fun _ h => ⟨b.active.other dis.symm h.2,h.1⟩⟩

#print axioms held
#print axioms ready
#print axioms survey
#print axioms joint_space
end ThreeCuts
end GNRS.Flat
