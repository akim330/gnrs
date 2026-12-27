import Proofs.Combinatorics.GNRSLiftInside
import Proofs.Combinatorics.GNRSAugmentLeap

/-!
# A new chord through the deleted region

A leap is realized in a set Q₂ whose gates are joined inside Q₂ to the
exits W₂ by many disjoint paths. Augmentation reroutes the jumps inside
Q₂ and gives a path from an unmarked gate a to an exit. On the other
side a path leads from an exit to a gate b inside Q₁. A connected set
joins the two exits. The three pieces together realize the chord {a,b},
disjointly from the leap and from any chords realized off Q₁ and Q₂.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Bend

/-- Use fewer paths of a linkage, and a larger set of sources. -/
theorem linkage_less {V : Type*} {G : SimpleGraph V} {S S' T : Set V} {j k : ℕ}
    (h : Grid.Linkage G S T k) (jk : j ≤ k) (sub : S ⊆ S') : Grid.Linkage G S' T j := by
  obtain ⟨a,b,p,ends,dis⟩ := h
  refine ⟨fun i => a (Fin.castLE jk i),fun i => b (Fin.castLE jk i),
    fun i => p (Fin.castLE jk i),fun i => ?_,fun i i' ne => ?_⟩
  · exact ⟨sub (ends _).1,(ends _).2⟩
  exact dis _ _ fun e => ne (Fin.castLE_injective jk e)

variable {V : Type*} {G : SimpleGraph V} {S Q₁ Q₂ W₁ W₂ : Set V} {n k t : ℕ}
  {g : Fin n → V} {P J N : Family n} {C B : Chord n → Set V}

theorem bridge (inj : Function.Injective g) (ht : 1 ≤ t) (lp : Leap P J k (2*(k+1)*t))
    (R : Ear.Routes G Q₂ g (P ∪ J) C)
    (link₂ : Grid.Linkage (G.induce Q₂) (Subtype.val ⁻¹' Set.range g)
      (Subtype.val ⁻¹' W₂) (2*(k+1)-1))
    (link₁ : Grid.Linkage (G.induce Q₁) (Subtype.val ⁻¹' Set.range g)
      (Subtype.val ⁻¹' W₁) 1)
    (s₁ : Q₁ ⊆ S) (s₂ : Q₂ ⊆ S) (dis : Disjoint Q₁ Q₂)
    (RN : Ear.Routes G S g N B) (off : ∀ q ∈ N, Disjoint (B q) (Q₁ ∪ Q₂))
    (join : ∀ w₁ ∈ W₁, ∀ w₂ ∈ W₂, ∃ X ⊆ S, (G.induce X).Connected ∧
      w₁ ∈ X ∧ w₂ ∈ X ∧ X ∩ Q₁ ⊆ {w₁} ∧ X ∩ Q₂ ⊆ {w₂} ∧
      Disjoint X (Set.range g) ∧ ∀ q ∈ N, Disjoint X (B q)) :
    ∃ P' ⊆ P, ∃ (J' : Family n) (a b : Fin n) (U : Chord n → Set V), Leap P' J' k t ∧
      (∀ z, Marked (P' ∪ J') z → g z ∈ Q₂) ∧ g a ∈ Q₂ ∧ g b ∈ Q₁ ∧ ¬ Marked (P' ∪ J') a ∧
      Ear.Routes G S g (insert {a,b} (P' ∪ J' ∪ N)) U := by
  obtain ⟨P',sub,_,J',U,A₂,lp',R',_,⟨_,⟨a,rfl⟩,w₂,hw₂,path,_,eq,in₂,gate₂,exit₂⟩,away⟩ :=
    Augment.augmentleap_in (k := k+1) (by omega) ht inj lp R link₂
  obtain ⟨A,st,arms,inA⟩ := Augment.of_induced link₁
  have conn₂ : (G.induce A₂).Connected := eq ▸ path.connected_induce_support
  have ha : g a ∈ A₂ := (show g a ∈ A₂ ∩ Set.range g by rw [gate₂]; rfl).1
  have hw : w₂ ∈ A₂ := (show w₂ ∈ A₂ ∩ W₂ by rw [exit₂]; rfl).1
  obtain ⟨w₁,hw₁,hW₁⟩ := arms.hit 0
  obtain ⟨hb,b,eb⟩ : st 0 ∈ A 0 ∩ Set.range g := by rw [arms.ends 0]; rfl
  have gate₁ : A 0 ∩ Set.range g = {g b} := by rw [eb]; exact arms.ends 0
  rw [← eb] at hb
  obtain ⟨X,inX,connX,x₁,x₂,only₁,only₂,noGate,noN⟩ := join w₁ hW₁ w₂ hw₂
  have old : ∀ q ∈ P' ∪ J', U q ⊆ Q₂ := fun q hq => (R'.route q hq).sub
  -- The joining set meets Q₂ in the exit only, which is on the spare path.
  have sep : ∀ q ∈ P' ∪ J', Disjoint (A 0 ∪ X ∪ A₂) (U q) := by
    intro q hq
    refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨?_,?_⟩,(away q hq).symm⟩
    · exact dis.mono (inA 0) (old q hq)
    refine Set.disjoint_left.mpr fun z hz hu => ?_
    have e : z = w₂ := only₂ ⟨hz,old q hq hu⟩
    exact Set.disjoint_left.mp (away q hq) hu (e ▸ hw)
  have sepN : ∀ q ∈ N, Disjoint (A 0 ∪ X ∪ A₂) (B q) := by
    intro q hq
    have h := (off q hq).symm
    refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨?_,noN q hq⟩,?_⟩
    · exact h.mono_left ((inA 0).trans Set.subset_union_left)
    exact h.mono_left (in₂.trans Set.subset_union_right)
  have conn : (G.induce (A 0 ∪ X ∪ A₂)).Connected := by
    have one := induce_union_connected (arms.conn 0).preconnected connX.preconnected
      ⟨w₁,hw₁,x₁⟩
    exact induce_union_connected one.preconnected conn₂.preconnected ⟨w₂,.inr x₂,hw⟩
  have new : Ear.Route G S g {a,b} (A 0 ∪ X ∪ A₂) := by
    refine ⟨Set.union_subset (Set.union_subset ((inA 0).trans s₁) inX) (in₂.trans s₂),conn,
      fun i => ?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ((h | h) | h)
      · have e : g i ∈ ({g b} : Set V) := gate₁ ▸ ⟨h,i,rfl⟩
        exact .inr (inj e)
      · exact (Set.disjoint_left.mp noGate h ⟨i,rfl⟩).elim
      have e : g i ∈ ({g a} : Set V) := gate₂ ▸ ⟨h,i,rfl⟩
      exact .inl (inj e)
    rintro (rfl | rfl)
    · exact .inr ha
    exact .inl (.inl hb)
  have big : Ear.Routes G S g (P' ∪ J') U :=
    ⟨fun q hq => ⟨(old q hq).trans s₂,(R'.route q hq).conn,(R'.route q hq).ends⟩,R'.disjoint⟩
  have all := routes_union big RN fun q hq q' hq' =>
    ((off q' hq').symm.mono_left ((old q hq).trans Set.subset_union_right))
  refine ⟨P',sub,J',a,b,_,lp',?_,in₂ ha,inA 0 hb,?_,all.add new fun q hq => ?_⟩
  · rintro z ⟨q,hq,hz⟩
    exact old q hq (((R'.route q hq).ends z).mpr hz)
  · rintro ⟨q,hq,hz⟩
    exact Set.disjoint_left.mp (away q hq) (((R'.route q hq).ends a).mpr hz) ha
  split_ifs with h
  · exact sep q h
  exact sepN q ((Finset.mem_union.mp hq).resolve_left h)

#print axioms linkage_less
#print axioms bridge
end GNRS.Tiles
