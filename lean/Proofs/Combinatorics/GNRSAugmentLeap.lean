import Proofs.Combinatorics.GNRSAugmentFree
import Proofs.Combinatorics.GNRSAugmentInput
import Proofs.Combinatorics.GNRSAugmentJoin
import Proofs.Combinatorics.GNRSAugmentOutput
import Proofs.Combinatorics.GNRSAugmentTarget

/-!
# KTW leap augmentation

Lemma `augmentleap` in `secSpaths.tex` of Kawarabayashi, Thomas and Wollan,
arXiv:2010.12397. The starting separation is exactly 2kl. No finiteness
of the host is needed for the proof, since we minimize natural costs
of finite paths and delete members of finite families.

* `augmentleap` uses a linkage in the given graph.
* `augmentleap_in` keeps all the new paths in a prescribed set.
* `leapAugmentation` gives the finite-host interface.
-/

namespace GNRS.Augment
open SimpleGraph Finset
universe u

variable {V : Type*} {G : SimpleGraph V} {S Z : Set V} {n k l : ℕ}
  {f : Fin n → V} {P Q : Bend.Family n} {U : Bend.Chord n → Set V}

/-- Forgetting the subtype labels preserves the number of deletions. -/
lemma kept (K : Finset ↥P) :
    K.image Subtype.val ⊆ P ∧ (P \ K.image Subtype.val).card = (univ \ K).card := by
  have sub : K.image Subtype.val ⊆ P := by
    intro p hp
    obtain ⟨c,_,rfl⟩ := mem_image.mp hp
    exact c.property
  refine ⟨sub,?_⟩
  rw [card_sdiff_of_subset sub,card_image_of_injective _ Subtype.val_injective,
    card_sdiff_of_subset (subset_univ K),card_univ,Fintype.card_coe]

/-- Disentangle a leap from disjoint terminal-to-target arms. Number
each base path by its chord and each jump by its original chord. Only
the former labels are required to agree with the output chords. -/
theorem augmentleap_arms {A : Fin (2*k - 1) → Set V} {s : Fin (2*k - 1) → V}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (inj : Function.Injective f)
    (leap : Bend.Leap P Q (k - 1) (2*k*l)) (routes : Ear.Routes G S f (P ∪ Q) U)
    (R : Arms G (Set.range f) Z A s) (inside : ∀ j, A j ⊆ S) :
    Augmented G S f Z P U k l := by
  have left : P ⊆ P ∪ Q := subset_union_left
  have right : Q ⊆ P ∪ Q := subset_union_right
  have pm := leap.matching.mono left
  have num : Fintype.card ↥Q = k - 1 := (Fintype.card_coe Q).trans leap.card
  -- Before rerouting, all jump endpoints miss every base chord.
  obtain ⟨p,q,a,b,B,D,sep,long,far⟩ := input inj leap routes
  obtain ⟨K,loss,E,x,y,W,new,sub,apart,length,distance,path,oldW,newW⟩ :=
    free (bit P f) hk hl B D sep R
      (fun c => (routes.route _ (left c.property)).sub)
      (fun i => (routes.route _ (right i.property)).sub)
      inside num (Fintype.card_fin _) long far
  -- The retained base reserves avoid every new pair and the spare.
  obtain ⟨subP,count⟩ := kept K
  have old := routes.mono (subP.trans left)
  have mixed (c : Bend.Chord n) (hc : c ∈ K.image Subtype.val) :
      ∀ i, Disjoint (U c) (E i) := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact apart r hr
  have avoid (c : Bend.Chord n) (hc : c ∈ K.image Subtype.val) : Disjoint (U c) W := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact oldW r hr
  -- Read distances on the retained family only, since a fresh endpoint
  -- may be a former endpoint of a discarded base chord.
  obtain ⟨u,v,hx,hy,ne,disjoint,unused,long',far'⟩ :=
    output inj K old new mixed pm hl length distance
  have result := assemble (pm.mono subP) (leap.transaction.mono subP)
    (leap.planar.mono subP) num ne disjoint unused long' far'
  rw [hx,hy] at new
  obtain ⟨U',realized,same,away⟩ :=
    join inj old new sub mixed disjoint result.disjoint avoid newW
  exact ⟨_,subP,count.le.trans loss,_,U',W,result,realized,same,path,away⟩

/-- KTW leap augmentation confined to S. The source and target sets
of the linkage are the original sets restricted to the induced graph. -/
theorem augmentleap_in (hk : 1 ≤ k) (hl : 1 ≤ l) (inj : Function.Injective f)
    (leap : Bend.Leap P Q (k - 1) (2*k*l)) (routes : Ear.Routes G S f (P ∪ Q) U)
    (link : Grid.Linkage (G.induce S) (Subtype.val ⁻¹' Set.range f)
      (Subtype.val ⁻¹' Z) (2*k - 1)) : Augmented G S f Z P U k l := by
  obtain ⟨A,s,R,inside⟩ := of_induced link
  exact augmentleap_arms hk hl inj leap routes R inside

/-- KTW leap augmentation in the supplied graph. The routes may have
started in a smaller region. The new paths may use the whole graph
where the linkage is given. -/
theorem augmentleap (hk : 1 ≤ k) (hl : 1 ≤ l) (inj : Function.Injective f)
    (leap : Bend.Leap P Q (k - 1) (2*k*l)) (routes : Ear.Routes G S f (P ∪ Q) U)
    (link : Grid.Linkage G (Set.range f) Z (2*k - 1)) :
    Augmented G Set.univ f Z P U k l := by
  have full : Ear.Routes G Set.univ f (P ∪ Q) U := by
    refine ⟨?_,routes.disjoint⟩
    intro c hc
    exact ⟨Set.subset_univ _,(routes.route c hc).conn,(routes.route c hc).ends⟩
  obtain ⟨A,s,R⟩ := of_linkage link
  exact augmentleap_arms hk hl inj leap full R (fun _ => Set.subset_univ _)

/-- The shared universe-polymorphic statement for finite host graphs. -/
theorem leapAugmentation : LeapAugmentation.{u} := by
  intro V _ G S Z n k l f P Q U
  exact augmentleap_in

#print axioms kept
#print axioms augmentleap_arms
#print axioms augmentleap_in
#print axioms augmentleap
#print axioms leapAugmentation
end GNRS.Augment
