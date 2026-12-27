import Proofs.Combinatorics.GNRSStripActive

/-!
# An ordered family of reserves in the joint search graph

A linkage on the earlier gate rows is extended up to the first
roots of the shifted channels. The two channels may have different
numbers of columns and independent numbers of intermediate rows.
Only the mesh height must agree.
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


/-- The Menger test takes place before either extension. -/
def linked (f : Fin k → Fin n) (g : Fin k → Fin n') :=
  Grid.Linkage (b.gate.rest ⊓ b'.gate.rest) (U.outgoing a f) (T.outgoing a' g) k

variable (e : U.Available (b.host ⊓ b'.host) a (c+q))
    (e' : T.Available (b.host ⊓ b'.host) a' (c'+q'))

/-- Extend each selected path at each of its two ends, retaining
the original index maps of its outgoing gates. -/
theorem linked_across (dis : Disjoint K J) (link : b.linked b' f g) :
    ∃ α β : Fin k → Fin k, ∃ W,
      Channel.Across (b.host ⊓ b'.host) (b.active.society ∩ b'.active.society)
        (e.channel.band 1 (c-1) ∪ e'.channel.band 1 (c'-1))
        (U.stop a ∘ (f ∘ α)) (T.stop a' ∘ (g ∘ β)) W := by
  have pos := b.space
  have pos' := b'.space
  rw [e.channel_band (by omega),e'.channel_band (by omega)]
  obtain ⟨l,r⟩ := b.gate.joint b'.gate dis
  exact b.low.from_linkage b.nest b'.nest b'.low dis l r b.pos b'.pos
    (by have := b.depth; omega) (by have := b'.depth; omega)
    link (b.early b') (b.enlarged b') (b.departure b' dis)
    (fun _ h => (b'.departure b dis.symm h).symm)
    (e.line a le_rfl (by omega)) (e'.line a' le_rfl (by omega))

theorem ordered {w : ℕ} (dis : Disjoint K J) (link : b.linked b' f g)
    (o : Fin n) (o' : Fin n') (hw : 0 < w) (wide : (w-1)*(w-1) < k) :
    ∃ α β : Fin w → Fin k, ∃ W rev,
      StrictMono (Bend.clock o ∘ (f ∘ α)) ∧ Channel.Sorted o' (g ∘ β) rev ∧
      Channel.Across (b.host ⊓ b'.host) (b.active.society ∩ b'.active.society)
        (e.channel.band 1 (c-1) ∪ e'.channel.band 1 (c'-1))
        (e.channel.stop (1-1) ∘ (f ∘ α)) (e'.channel.stop (1-1) ∘ (g ∘ β)) W := by
  obtain ⟨α,β,W,r⟩ := b.linked_across b' e e' dis link
  obtain ⟨p,rev,up,down,h⟩ := r.ordered o o' hw wide
  exact ⟨α ∘ p,β ∘ p,W ∘ p,rev,up,down,h⟩

#print axioms linked
#print axioms linked_across
#print axioms ordered
end ThreeCuts
end GNRS.Flat
