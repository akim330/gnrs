import Proofs.Combinatorics.GNRSDiscTorso

/-!
# Forcing distinct contacts of one discarded component

A connected set in the patch touches the component and meets K.
Follow it to the first retained vertex to obtain a contact belonging
to that very set. Four disjoint sets of this kind contradict Small.
-/

namespace GNRS.Flat
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {H K A B C D : Set V} {x y : V}

theorem part_contact (sub : A ⊆ H) (conn : (G.induce A).Connected)
    (meet : (A ∩ K).Nonempty) (hit : y ∈ A) (start : y ∈ part G (H \ K) x) :
    (A ∩ ports G K (part G (H \ K) x)).Nonempty := by
  have init : y ∈ A \ K := ⟨hit,(part_sub G _ _ start).2⟩
  obtain ⟨u,hu,v,⟨hv,vk⟩,e⟩ := part_exit conn init meet
  have visit : Via G (H \ K) y u := Via.mono hu (sdiff_subset_sdiff_left sub)
  exact ⟨v,hv,vk,u,Via.trans start visit,e.symm⟩

theorem touch_contact (sub : A ⊆ H) (conn : (G.induce A).Connected)
    (meet : (A ∩ K).Nonempty) (hit : Touch G (part G (H \ K) x) A) :
    (A ∩ ports G K (part G (H \ K) x)).Nonempty := by
  obtain ⟨u,hu,y,hy,e⟩ := hit
  by_cases ky : y ∈ K
  · exact ⟨y,hy,ky,u,hu,e.symm⟩
  exact part_contact sub conn meet hy (part_closed hu ⟨sub hy,ky⟩ e)

/-- Four disjoint sites containing neighbors of the same off-K
component contradict the bound of three. -/
theorem four_contacts [Finite V] (small : Small G H K) (hx : x ∈ H \ K)
    (a : (A ∩ ports G K (part G (H \ K) x)).Nonempty)
    (b : (B ∩ ports G K (part G (H \ K) x)).Nonempty)
    (c : (C ∩ ports G K (part G (H \ K) x)).Nonempty)
    (d : (D ∩ ports G K (part G (H \ K) x)).Nonempty)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) : False := by
  obtain ⟨u,hu,up⟩ := a
  obtain ⟨v,hv,vp⟩ := b
  obtain ⟨y,hy,yp⟩ := c
  obtain ⟨z,hz,zp⟩ := d
  apply (small _ (part_sub G _ x) (part_connected G hx)).not_gt
  exact (Set.three_lt_ncard_iff (Set.toFinite _)).mpr ⟨u,v,y,z,up,vp,yp,zp,
    fun e => Set.disjoint_left.mp ab hu (e ▸ hv),
    fun e => Set.disjoint_left.mp ac hu (e ▸ hy),
    fun e => Set.disjoint_left.mp ad hu (e ▸ hz),
    fun e => Set.disjoint_left.mp bc hv (e ▸ hy),
    fun e => Set.disjoint_left.mp bd hv (e ▸ hz),
    fun e => Set.disjoint_left.mp cd hy (e ▸ hz)⟩

#print axioms part_contact
#print axioms touch_contact
#print axioms four_contacts

end GNRS.Flat
