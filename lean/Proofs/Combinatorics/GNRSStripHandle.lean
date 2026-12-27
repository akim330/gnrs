module

public import Proofs.Combinatorics.GNRSStripBridge

/-!
# The high-connectivity outcome gives an actual second strip

The two assignments first come from Menger at the inner gate
rows. One extra step on each side keeps all remaining contacts
outside both bands. The guarded two-wheel theorem now operates
in the joint host. Transfer its patch to the actual remaining
graph before reading the two orders for the handle.
-/

@[expose] public section

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
    {Z K R J S D X Y : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y : V}


namespace ThreeCuts

variable {q r' t w p : ℕ} {f : Fin k → Fin n} {g : Fin k → Fin n'}
    (b : ThreeCuts G Z K R D₀ U a c q)
    (b' : ThreeCuts G Z J S D₁ T a' c' q)


theorem bridge_of_linked (dis : Disjoint K J) (link : b.linked b' f g)
    (room : 6*p+3 ≤ q) (hw : 0 < w) (large : (w-1)*(w-1) < k)
    (wide : guardedWidth p t ≤ w)
    (deep : 1+2*Mesh.jumpCost p+3+r ≤ c) (deep' : 1+2*Mesh.jumpCost p+3+r' ≤ c')
    (no : ¬ Problem.Minor (completeGraph (Fin p)) (b.host ⊓ b'.host)) :
    Nonempty (b.Bridge b' p t w r r') := by
  obtain ⟨e,e'⟩ := b.both b' dis
  obtain ⟨sub,sub'⟩ := b.joint_space b' dis
  obtain ⟨s,eq⟩ := b.survey e inf_le_left inter_subset_left sub
  obtain ⟨s',eq'⟩ := b'.survey e' inf_le_right inter_subset_right sub'
  have h := b.ready e inter_subset_left sub
  have h' := b'.ready e' inter_subset_right sub'
  have hk : 0 < k := (Nat.zero_le _).trans_lt large
  obtain ⟨α,β,W,rev,up,down,across⟩ :=
    b.ordered b' e e' dis link (f ⟨0,hk⟩) (g ⟨0,hk⟩) hw large
  have bands := dis.mono (b.held e 1 (c-1) (by omega)) (b'.held e' 1 (c'-1) (by omega))
  have off := dis.mono (b.held e c q le_rfl) (b'.held e' c' q le_rfl)
  obtain ⟨M,m,u,Z,i,x,d,A,T₀,X,Y,F,v,v',paid,dry,dry'⟩ :=
    s.guarded_two s' h h' room hw up down across dis bands off t r r' wide deep deep' no
  have order := paid.chosen.pair u.upper u.lower
  have patch := paid.chosen.insert.restrict (b.agrees b')
  have old := e.channel_rim (Nat.le_add_right c q)
  have old' := e'.channel_rim (Nat.le_add_right c' q)
  rw [old,old'] at order patch
  refine ⟨⟨_,paid.chosen.small,b.sheltered eq dry,b'.sheltered eq' dry',
    d,A,T₀,X,Y,F,patch,order,M,?_⟩⟩
  have keep : ∃ (m : Marks M (nodes (e.channel.wheel c).rim ∪ nodes (e'.channel.wheel c').rim)),
      ∃ l x y, Chosen m t l x y (M.pay (guarded t wide) Z i) d A T₀ X Y F :=
    ⟨m,_,_,_,paid.chosen⟩
  rw [old,old'] at keep
  exact keep
end ThreeCuts
end GNRS.Flat
